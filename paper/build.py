#!/usr/bin/env python3
"""Build the offline MathML edition. Requires Python 3.10+ and Pandoc 3."""
import argparse
import base64
import html
import json
import mimetypes
import os
import re
import subprocess
import tempfile
from pathlib import Path
from html.parser import HTMLParser
from urllib.parse import quote, unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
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
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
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


def render(path, included, theorems):
    tree=json.loads(pandoc(['-f','markdown+tex_math_single_backslash','-t','json',str(path)]))
    slug=docid(path)
    title = None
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
    if path.name != 'statement-audit.md':
        # Header, table cell, caption and already-authored link text are left intact.
        for block in tree['blocks']:
            if block['t'] == 'Para':
                block['c'] = prose_theorem_links(block['c'], theorems)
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
            if kind=='Image':
                mime=mimetypes.guess_type(target.name)[0]
                dest[0]=f'data:{mime};base64,'+base64.b64encode(target.read_bytes()).decode()
            elif target in included:
                fragment = unquote(url.fragment)
                dest[0] = '#' + docid(target) + (('--' + fragment) if fragment and fragment != docid(target) else '')
            elif target.suffix == '.lean' and url.fragment:
                lines = re.fullmatch(r'L([1-9]\d*)(?:-L([1-9]\d*))?', url.fragment)
                count = len(target.read_text().splitlines())
                if not lines or not (1 <= int(lines[1]) <= int(lines[2] or lines[1]) <= count):
                    raise ValueError(f'Invalid Lean line locator {dest[0]} in {path.name}')
                dest[0] = quote(target.relative_to(ROOT).as_posix(), safe='/') + '#' + url.fragment
                if path.name == 'statement-audit.md':
                    line_span = lines[1] + ('–' + lines[2] if lines[2] else '')
                    c[1].extend([{'t': 'Space'}, {
                        't': 'Span',
                        'c': [['', ['source-locator'], []], [
                            {'t': 'Str', 'c': f'({target.name}:{line_span})'}]],
                    }])
            else:
                dest[0]=quote(target.relative_to(ROOT).as_posix(),safe='/')+('#'+url.fragment if url.fragment else '')
    body=pandoc(['-f','json','-t','html5','--mathml','--syntax-highlighting=none','--wrap=none'],json.dumps(tree))
    body=re.sub(r'(<math display="inline"[^>]*>.*?</math>)',
                lambda m:'<span class="inline-equation">'+m[1]+'</span>',body,flags=re.DOTALL)
    if title is None:
        raise ValueError(f'Missing chapter title in {path.name}')
    return body, title, sections


class LinkCheck(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids=set()
        self.jumps=set()

    def handle_starttag(self, tag, attrs):
        attr=dict(attrs)
        anchor=attr.get('id')
        if anchor:
            if anchor in self.ids:
                raise ValueError(f'Duplicate id {anchor}')
            self.ids.add(anchor)
        href=attr.get('href','')
        if href.startswith('#'):
            self.jumps.add(unquote(href[1:]))
        elif href and href != 'paper.pdf' and not urlsplit(href).scheme and not (ROOT/unquote(urlsplit(href).path)).exists():
            raise ValueError(f'Broken local source or data link {href}')
        if tag in ('img','script') and attr.get('src') and not attr['src'].startswith('data:'):
            raise ValueError(f'Unembedded resource {attr["src"]}')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,default=ROOT/'paper.html')
    a=p.parse_args()
    if a.output.resolve().parent!=ROOT:
        p.error('Write the edition at the repository root so source and data links resolve.')
    included = {ROOT / name for name in SOURCES}
    articles, contents, theorems = [], [], {}
    for name in SOURCES:
        path = ROOT / name
        body, chapter_title, sections = render(path, included, theorems)
        if name == SOURCES[0]:
            title = chapter_title
            role = 'opening'
            entries = [(docid(path), 'Overview'), *sections]
            contents.append('<li class="opening-links">' + ''.join(
                f'<a href="#{escape(ref)}">{escape(label)}</a>' for ref, label in entries) + '</li>')
        else:
            role = 'appendix' if name in APPENDICES else 'chapter'
            label = chapter_title
            if name in APPENDICES and not label.lower().startswith('appendix '):
                label = f'Appendix {APPENDICES[name]}. {label}'
            contents.append(f'<li><a href="#{docid(path)}">{escape(label)}</a></li>')
        articles.append(f'<section class="{role} {docid(path)}">{body}</section>')
    style = (ROOT / 'paper/edition.css').read_text()
    parts = {'TITLE': escape(title), 'STYLE': style, 'CONTENTS': ''.join(contents), 'TEXT': '\n'.join(articles)}
    template=(ROOT/'paper/edition.html').read_text()
    document=re.sub(r'@@([A-Z]+)@@',lambda m:parts[m[1]],template)
    audit=LinkCheck()
    audit.feed(document)
    if audit.jumps-audit.ids:
        raise ValueError(f'Broken internal anchors: {sorted(audit.jumps-audit.ids)}')
    with tempfile.NamedTemporaryFile(dir=ROOT,suffix='.html',mode='w',delete=False) as out:
        out.write(document)
    os.chmod(out.name,0o644)
    os.replace(out.name,a.output)
    nmath=document.count('<math ')
    nfig=document.count('src="data:image/')
    print(f'{a.output.name}: four main chapters, two appendices, '
          f'{nmath} MathML expressions, {nfig} embedded figures')


if __name__=='__main__':
    main()
