#!/usr/bin/env python3
"""Build the offline MathML and GitHub Markdown editions. Requires Python 3.10+ and Pandoc 3."""
import argparse
import base64
from copy import deepcopy
from functools import cache
import html
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path
from html.parser import HTMLParser
from urllib.parse import quote, unquote, urlsplit

PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parent
SOURCES = (
    'manuscript.md',
    'smooth-proof.md',
    'relu-proof.md',
    'empirical-study.md',
    'numerical-appendix.md',
    'statement-audit.md',
)
APPENDICES = {'numerical-appendix.md': 'A', 'statement-audit.md': 'B'}
escape = html.escape


def pandoc(args, data=None):
    result = subprocess.run(['pandoc', '--fail-if-warnings', *args], input=data,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, cwd=PAPER)
    if result.returncode:
        raise RuntimeError(result.stderr)
    return result.stdout


def docid(path):
    return path.stem.replace('_', '-')


def nodes(obj):
    if isinstance(obj, dict):
        if 't' in obj:
            yield obj
        for v in obj.values():
            yield from nodes(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from nodes(v)


def readable(inlines):
    """Plain text for the window title, bookmarks and table of contents."""
    parts = []
    for node in inlines:
        kind, value = node['t'], node.get('c')
        if kind == 'Str':
            parts.append(value)
        elif kind in ('Space', 'SoftBreak', 'LineBreak'):
            parts.append(' ')
        elif kind in ('Code', 'Math'):
            parts.append(value[-1])
        elif kind in ('Emph', 'Strong', 'SmallCaps', 'Superscript', 'Subscript'):
            parts.append(readable(value))
        elif kind in ('Link', 'Image', 'Span', 'Quoted'):
            parts.append(readable(value[1]))
        else:
            raise ValueError(f'Unsupported inline element in a heading: {kind}')
    return ''.join(parts).strip()


def normalized_tex(expr):
    # Pandoc's TeX reader recognizes the modern grouped font commands.
    expr = re.sub(r'\{\\(rm|bf|it|cal)(?![a-zA-Z])\s*([^{}]+)\}',
                  lambda m:'{\\math'+m[1]+'{'+m[2]+'}}', expr)
    # texmath omits \tag in visible MathML; preserve numbered cross-references.
    return re.sub(r'\\tag\{([^{}]+)\}',r'\\qquad\\text{(\1)}',expr)


def prose_theorem_links(inlines, theorems):
    """Link literal theorem references in ordinary prose, preserving punctuation."""
    linked = []
    i = 0
    while i < len(inlines):
        group = inlines[i:i + 3]
        if (len(group) == 3 and group[0] == {'t': 'Str', 'c': 'Theorem'}
                and group[1]['t'] in ('Space', 'SoftBreak') and group[2]['t'] == 'Str'):
            match = re.fullmatch(r'([123])([.,;:)]*)', group[2]['c'])
            if match and match[1] in theorems:
                linked.append({'t': 'Link', 'c': [
                    ['', [], []], [*group[:2], {'t': 'Str', 'c': match[1]}],
                    [f'manuscript.md#{theorems[match[1]]}', '']]})
                if match[2]:
                    linked.append({'t': 'Str', 'c': match[2]})
                i += 3
                continue
        linked.append(inlines[i])
        i += 1
    return linked


MATH_ENVS = {
    'definition': 'Definition',
    'lemma': 'Lemma',
    'proposition': 'Proposition',
    'corollary': 'Corollary',
    'remark': 'Remark',
}


def format_math_envs(blocks, slug, base_level, counter):
    """Number and format AMS-style definition/lemma/proposition/corollary/remark/proof divs."""
    for block in blocks:
        if block['t'] == 'Header':
            level = block['c'][0]
            if (slug == 'manuscript' and level == base_level + 1) or (slug != 'manuscript' and level == base_level):
                counter[0] += 1
                counter[1] = 0
        elif block['t'] == 'Div':
            attrs, inner = block['c']
            ident, classes, kvs = attrs
            kv = dict(kvs)
            env_cls = next((c for c in classes if c in MATH_ENVS), None)
            if env_cls:
                counter[1] += 1
                label_name = f"{MATH_ENVS[env_cls]} {counter[0]}.{counter[1]}"
                title = kv.get('title', '')
                head = f"{label_name} ({title})." if title else f"{label_name}."
                if ident:
                    attrs[0] = f"{slug}--{ident}"
                if 'math-env' not in classes:
                    classes.insert(0, 'math-env')
                prefix = [{'t': 'Strong', 'c': [{'t': 'Str', 'c': head}]}, {'t': 'Space'}]
                if inner and inner[0]['t'] == 'Para':
                    inner[0]['c'] = prefix + inner[0]['c']
                else:
                    inner.insert(0, {'t': 'Para', 'c': prefix[:-1]})
            elif 'proof' in classes:
                title = kv.get('title', '')
                head = f"{title}." if title else "Proof."
                if 'math-proof' not in classes:
                    classes.insert(0, 'math-proof')
                prefix = [{'t': 'Emph', 'c': [{'t': 'Str', 'c': head}]}, {'t': 'Space'}]
                if inner and inner[0]['t'] == 'Para':
                    inner[0]['c'] = prefix + inner[0]['c']
                else:
                    inner.insert(0, {'t': 'Para', 'c': prefix[:-1]})
                qed = [{'t': 'Space'}, {'t': 'Span', 'c': [['', ['qed'], []], [{'t': 'Str', 'c': '□'}]]}]
                if inner and inner[-1]['t'] == 'Para':
                    inner[-1]['c'].extend(qed)
                else:
                    inner.append({'t': 'Para', 'c': qed[1:]})


def chapter(path, included, theorems, env_counter):
    tree=json.loads(pandoc(['-f','markdown+tex_math_single_backslash','-t','json',str(path)]))
    slug=docid(path)
    title = None
    audit_count = 0
    headings = [n for n in nodes(tree['blocks']) if n['t'] == 'Header']
    if not headings:
        raise ValueError(f'Missing chapter title in {path.name}')
    base_level = headings[0]['c'][0]
    if base_level not in (1, 2) or (path.name == SOURCES[0] and base_level != 1):
        raise ValueError(f'Unexpected chapter heading level in {path.name}')
    if path.name == SOURCES[0]:
        for header in headings:
            match = re.match(r'Theorem ([123])\b', readable(header['c'][2]))
            if match:
                theorems[match[1]] = header['c'][1][0]
        if set(theorems) != {'1', '2', '3'}:
            raise ValueError('Expected the three numbered main theorem headings in the opening chapter')
    format_math_envs(tree['blocks'], slug, base_level, env_counter)
    if path.name != 'statement-audit.md':
        # Header, table cell, caption and already-authored link text are left intact.
        def link_blocks(blocks):
            for block in blocks:
                if block['t'] in ('Para', 'Plain'):
                    block['c'] = prose_theorem_links(block['c'], theorems)
                elif block['t'] == 'Div':
                    link_blocks(block['c'][1])
                elif block['t'] == 'OrderedList':
                    for item in block['c'][1]:
                        link_blocks(item)
                elif block['t'] == 'BulletList':
                    for item in block['c']:
                        link_blocks(item)
        link_blocks(tree['blocks'])
    sections = []
    appendix = APPENDICES.get(path.name)
    for n in nodes(tree['blocks']):
        kind, c = n['t'], n.get('c')
        if kind == 'Header':
            level, attrs, content = c
            text = readable(content)
            if level == base_level:
                if title is not None:
                    raise ValueError(f'Multiple chapter titles in {path.name}')
                title = text
                attrs[0] = slug
                if path.name == SOURCES[0]:
                    for index, item in enumerate(content):
                        if item['t'] == 'Str' and item['c'].endswith(':'):
                            subtitle = content[index + 1:]
                            if subtitle and subtitle[0]['t'] == 'Space':
                                subtitle = subtitle[1:]
                            if subtitle:
                                content[index + 1:] = [{'t': 'Space'}, {'t': 'Span', 'c': [
                                    ['', ['subtitle'], []], subtitle]}]
                            break
                if appendix and not re.match(r'Appendix\s+[A-Z]\b', text, re.I):
                    content[:0] = [{'t': 'Str', 'c': f'Appendix {appendix}.'}, {'t': 'Space'}]
            else:
                attrs[0] = slug + '--' + attrs[0]
            if re.match(r'Theorem\s+[1-3]\b', text):
                attrs[1].append('theorem-heading')
            if level == base_level + 1 or ('theorem-heading' in attrs[1] and level == base_level + 2):
                sections.append((attrs[0], text))
            if path.name != SOURCES[0]:
                c[0] = min(6, level - base_level + 2)
        elif kind=='Math':
            c[1]=normalized_tex(c[1])
        elif kind in ('Image','Link'):
            dest=c[2]
            url=urlsplit(dest[0])
            if url.scheme or url.netloc:
                if kind=='Image':
                    raise ValueError(f'Remote image in {path}: {dest[0]}')
                continue
            target=(path.parent/unquote(url.path)).resolve() if url.path else path
            if not target.exists() or not target.is_relative_to(ROOT):
                raise ValueError(f'Invalid local reference {dest[0]} in {path.name}')
            if kind == 'Image':
                if target.suffix.lower() != '.png' or not readable(c[1]):
                    raise ValueError(f'Expected a local PNG and an informative caption in {path.name}')
            elif target in included:
                fragment = unquote(url.fragment)
                dest[0] = '#' + docid(target) + (('--' + fragment) if fragment and fragment != docid(target) else '')
            elif target.suffix == '.lean' and url.fragment:
                lines = re.fullmatch(r'L([1-9]\d*)(?:-L([1-9]\d*))?', url.fragment)
                count = len(lean_lines(target))
                if not lines or not (1 <= int(lines[1]) <= int(lines[2] or lines[1]) <= count):
                    raise ValueError(f'Invalid Lean line locator {dest[0]} in {path.name}')
                dest[0] = quote(os.path.relpath(target, PAPER), safe='/') + '#' + url.fragment
                if path.name == 'statement-audit.md':
                    leaf = readable(c[1]).split('.')[-1]
                    line = lean_lines(target)[int(lines[1]) - 1]
                    if not re.search(r"(?<![\w'])" + re.escape(leaf) + r"(?![\w'])", line):
                        raise ValueError(f'{path.name}: {leaf} is missing from {target.name}:{lines[1]}')
                    audit_count += 1
                    line_span = lines[1] + ('–' + lines[2] if lines[2] else '')
                    loc_file = (target.relative_to(ROOT).as_posix()
                                if target.parent.name in ('Challenge', 'Solution')
                                else target.name)
                    c[1].extend([{'t': 'Space'}, {
                        't': 'Span',
                        'c': [['', ['source-locator'], []], [
                            {'t': 'Str', 'c': f'({loc_file}:{line_span})'}]],
                    }])
            else:
                dest[0]=quote(os.path.relpath(target, PAPER),safe='/')+('#'+url.fragment if url.fragment else '')
    if path.name == 'statement-audit.md' and audit_count != 108:
        raise ValueError(f'Expected 108 declaration locators in Appendix B, found {audit_count}')
    return tree, title, sections


@cache
def lean_lines(target):
    return target.read_text().splitlines()


def as_div(blocks, classes=(), anchor=''):
    return {'t': 'Div', 'c': [[anchor, list(classes), []], blocks]}


def link(label, href):
    return {'t': 'Link', 'c': [['', [], []], [{'t': 'Str', 'c': label}], [href, '']]}


def joined_document():
    theorems, contents, chapters = {}, [], []
    env_counter = [0, 0]
    included = {PAPER / name for name in SOURCES}
    for name in SOURCES:
        path = PAPER / name
        tree, title, sections = chapter(path, included, theorems, env_counter)
        slug = docid(path)
        if name == SOURCES[0]:
            paper_title = title
            role = 'opening'
            contents.append((slug, 'Overview', sections))
        elif name in APPENDICES:
            if name == 'numerical-appendix.md':
                ref_heading = {'t': 'Header', 'c': [2, ['references', [], []], [{'t': 'Str', 'c': 'References'}]]}
                chapters.append(as_div([ref_heading, as_div([], anchor='refs')], ['chapter', 'bibliography']))
                contents.append(('references', 'References', []))
            role = 'appendix'
            appendix_title = title if title.startswith('Appendix ') else f'Appendix {APPENDICES[name]}. {title}'
            contents.append((slug, appendix_title, []))
        else:
            role = 'chapter'
            contents.append((slug, title, []))
        chapters.append(as_div(tree['blocks'], [role, slug]))
    tree['blocks'] = chapters
    cited = {c['citationId'] for node in nodes(chapters) if node['t'] == 'Cite' for c in node['c'][0]}
    if not cited:
        raise ValueError('No Pandoc citations found in the manuscript')
    tree = json.loads(pandoc(['-f', 'json', '-t', 'json', '--citeproc', '--bibliography=references.bib',
                              '-M', 'link-citations=true'], json.dumps(tree)))
    refs = {n['c'][0][0][4:]: n for n in nodes(tree['blocks'])
            if n['t'] == 'Div' and 'csl-entry' in n['c'][0][1]}
    if set(refs) != cited:
        raise ValueError('Cited keys and bibliography entries differ')
    for key, entry in refs.items():
        if not any(n['t'] == 'Link' and n['c'][2][0].startswith('https://') for n in nodes(entry)):
            raise ValueError(f'Missing linked bibliographic identifier for {key}')
    return tree, paper_title, contents, len(cited)


class LinkCheck(HTMLParser):
    def __init__(self, offline):
        super().__init__()
        self.ids = set()
        self.jumps = set()
        self.offline = offline
        self.figures = 0
        self.locators = 0
        self.math = 0

    def handle_starttag(self, tag, attrs):
        attr = dict(attrs)
        anchor = attr.get('id')
        if anchor:
            if anchor in self.ids:
                raise ValueError(f'Duplicate id {anchor}')
            self.ids.add(anchor)
        href = attr.get('href', '')
        if href.startswith('#'):
            self.jumps.add(unquote(href[1:]))
        elif href and not urlsplit(href).scheme:
            target = unquote(urlsplit(href).path)
            if target not in ('paper.html', 'paper-reader.md') and not (PAPER / target).exists():
                raise ValueError(f'Broken local source or data link {href}')
        if tag == 'img':
            self.figures += 1
            if not attr.get('alt'):
                raise ValueError('Figure has no alternative text')
        if self.offline and tag in ('img', 'script', 'link', 'iframe', 'source', 'object'):
            resource = attr.get('src') or attr.get('href') or attr.get('data')
            if resource and not resource.startswith('data:'):
                raise ValueError(f'Unembedded resource {resource}')
        self.math += tag == 'math'
        self.locators += 'source-locator' in attr.get('class', '').split()

    def validate(self):
        missing = self.jumps - self.ids
        if missing:
            raise ValueError(f'Broken internal anchors: {sorted(missing)}')
        if self.figures != 3 or self.locators != 108:
            raise ValueError(f'Expected 3 figures and 108 printed declaration locators, found {self.figures} and {self.locators}')


def html_edition(tree, title, contents):
    doc = deepcopy(tree)
    articles = []
    for section in doc['blocks']:
        classes, blocks = section['c'][0][1], section['c'][1]
        for node in nodes(blocks):
            if node['t'] == 'Image':
                dest = node['c'][2]
                image = (PAPER / unquote(dest[0])).read_bytes()
                dest[0] = 'data:image/png;base64,' + base64.b64encode(image).decode('ascii')
        body = pandoc(['-f', 'json', '-t', 'html5', '--mathml', '--syntax-highlighting=none', '--wrap=none'],
                      json.dumps({**doc, 'blocks': blocks}))
        body = re.sub(r'(<math display="inline"[^>]*>.*?</math>)',
                      r'<span class="inline-equation">\1</span>', body, flags=re.DOTALL)
        articles.append(f'<section class="{escape(" ".join(classes))}">{body}</section>')
    nav = []
    for slug, label, sections in contents:
        cls = ' class="opening-links"' if sections else ''
        entries = [(slug, label), *sections]
        nav.append(f'<li{cls}>' + ''.join(f'<a href="#{escape(ref)}">{escape(label)}</a>'
                                         for ref, label in entries) + '</li>')
    parts = {'TITLE': escape(title), 'STYLE': (PAPER / 'edition.css').read_text(),
             'CONTENTS': '\n'.join(nav), 'TEXT': '\n'.join(articles)}
    result = re.sub(r'@@([A-Z]+)@@', lambda m: parts[m[1]], (PAPER / 'edition.html').read_text())
    audit = LinkCheck(offline=True)
    audit.feed(result)
    audit.validate()
    return result, audit


def reader_edition(tree, contents, expected_math):
    # Native GitHub headings omit custom Pandoc IDs. Explicit anchors retain all
    # cross-chapter and citation destinations; the bodies remain ordinary GFM.
    blocks = []
    expected_ids = []
    for section in tree['blocks']:
        for block in section['c'][1]:
            if block['t'] == 'Header':
                anchor = block['c'][1][0]
                if anchor == 'manuscript--introduction':
                    items = [link(label, '#' + ref) for ref, label, _ in contents if ref != 'manuscript']
                    items.extend((link('PDF', 'paper.pdf'), link('Offline HTML', 'paper.html')))
                    nav = [{'t': 'Strong', 'c': [{'t': 'Str', 'c': 'Contents'}]}, {'t': 'Space'}]
                    for i, item in enumerate(items):
                        if i:
                            nav.extend([{'t': 'Space'}, {'t': 'Str', 'c': '·'}, {'t': 'Space'}])
                        nav.append(item)
                    blocks.append({'t': 'Para', 'c': nav})
                expected_ids.append(anchor)
            if block['t'] == 'Figure':
                # Keep TeX in the caption as native GitHub math, including its units.
                _, (_, caption), figure_body = block['c']
                blocks.extend(figure_body)
                blocks.extend(caption)
            elif block['t'] == 'Div' and (set(block['c'][0][1]) & {'math-env', 'math-proof'}):
                ident = block['c'][0][0]
                if ident:
                    blocks.append({'t': 'RawBlock', 'c': ['html', f'<a id="{escape(ident)}"></a>']})
                blocks.extend(block['c'][1])
            else:
                blocks.append(block)
    gfm = ['-f', 'json', '-t', 'gfm+tex_math_dollars', '--wrap=none']
    baseline = pandoc(gfm, json.dumps({**tree, 'blocks': blocks}))
    parsed = json.loads(pandoc(['-f', 'gfm', '-t', 'json'], baseline))
    auto_ids = [n['c'][1][0] for n in nodes(parsed['blocks']) if n['t'] == 'Header']
    if len(auto_ids) != len(expected_ids):
        raise ValueError('GitHub Markdown changed the heading structure')
    required = {ref for ref, auto in zip(expected_ids, auto_ids) if ref != auto}
    anchored = []
    for block in blocks:
        if block['t'] == 'Header' and (ref := block['c'][1][0]) in required:
            anchored.append({'t': 'RawBlock', 'c': ['html', f'<a id="{escape(ref)}"></a>']})
        anchored.append(block)
    result = pandoc(gfm, json.dumps({**tree, 'blocks': anchored}))
    audit = LinkCheck(offline=False)
    audit.feed(pandoc(['-f', 'gfm', '-t', 'html5', '--mathml', '--wrap=none'], result))
    audit.validate()
    if audit.math != expected_math:
        raise ValueError(f'GitHub edition rendered {audit.math} equations, HTML edition rendered {expected_math}')
    if '<div id="refs"' not in result or re.search(r'\[@[\w-]+', result):
        raise ValueError('GitHub reader contains unresolved citations or missing bibliography')
    return result


def publish(path, contents, check):
    if check:
        if not path.is_file() or path.read_bytes() != contents.encode('utf-8'):
            raise ValueError(f'{path.name} differs from its rebuild')
        return
    with tempfile.NamedTemporaryFile(dir=PAPER, suffix=path.suffix, mode='w', encoding='utf-8', delete=False) as out:
        out.write(contents)
    os.chmod(out.name, 0o644)
    os.replace(out.name, path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='rebuild and verify both published editions without writing')
    args = parser.parse_args()
    tree, title, contents, references = joined_document()
    document, audit = html_edition(tree, title, contents)
    reader = reader_edition(tree, contents, audit.math)
    publish(PAPER / 'paper.html', document, args.check)
    publish(PAPER / 'paper-reader.md', reader, args.check)
    print(f'paper/paper.html and paper/paper-reader.md: {len(SOURCES)} chapters and appendices, '
          f'{references} linked references, {audit.locators} declaration locators, '
          f'{audit.math} MathML expressions, {audit.figures} figures')


if __name__ == '__main__':
    main()
