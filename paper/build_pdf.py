#!/usr/bin/env python3
"""Typeset the six manuscript parts as one AMS preprint using Pandoc and pdfTeX."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from urllib.parse import quote, unquote, urlsplit

from proof_attachment import write_attachment

PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parent
PARTS = ("manuscript", "smooth-proof", "relu-proof", "empirical-study",
         "numerical-appendix", "statement-audit")
REPOSITORY = "https://github.com/zpconn/circle-finite-width-separation/blob/"
EPOCH = "1783814400"


def node(kind, content):
    return {"t": kind, "c": content}


def raw(kind, text):
    return node(kind, ["latex", text])


def plain(items):
    return "".join(item.get("c", " ") if item["t"] == "Str" else " " for item in items).strip()


def walk(value):
    if isinstance(value, list):
        for item in value:
            yield from walk(item)
    if isinstance(value, dict):
        if "t" in value:
            yield value
        for item in value.values():
            yield from walk(item)


def label_paragraph(blocks, label):
    line = blocks.pop(0)["c"]
    if line[0]["t"] == "Strong" and plain(line[0]["c"]) == label and line[1]["t"] == "Space":
        return node("MetaInlines", line[2:])
    if label == "Author" and len(line) == 1 and line[0]["t"] == "Strong":
        return node("MetaInlines", line[0]["c"])
    raise ValueError(f"Expected a paragraph beginning **{label}**")


def break_identifier(name):
    """Permit line breaks in long declaration names without changing their glyphs."""
    if not re.fullmatch(r"[A-Za-z0-9_.'/-]+", name):
        raise ValueError(f"Unexpected source identifier: {name}")
    parts = re.split(r"(?<=[._/])|(?<=[a-z])(?=[A-Z])", name)
    return r"\allowbreak{}".join(p.replace("_", r"\_") for p in parts)


def linkify_mentions(items):
    out = []
    i = 0
    while i < len(items):
        if (i + 2 < len(items) and (i > 0 or items[i] != node("Str", "Figure")) and items[i] in (node("Str", "Theorem"), node("Str", "Figure"))
                and items[i+1]["t"] == "Space" and items[i+2]["t"] == "Str"):
            match = re.fullmatch(r"([1-3])([.,:;)]?)", items[i+2]["c"])
            if match:
                label = items[i:i+2] + [node("Str", match[1])]
                out.append(node("Link", [["", [], []], label,
                             [f"#{items[i]['c'].lower()}-{match[1]}", ""]]))
                if match[2]:
                    out.append(node("Str", match[2]))
                i += 3
                continue
        out.append(items[i])
        i += 1
    return out


def source_notes(items):
    """Set a terminal group of provenance links in the predecessor's source-note style."""
    if not items or items[-1]["t"] != "Link":
        return items
    i = len(items) - 1
    while (i >= 4 and items[i-1]["t"] in ("Space", "SoftBreak") and items[i-2] == node("Str", "·")
           and items[i-3]["t"] in ("Space", "SoftBreak") and items[i-4]["t"] == "Link"):
        i -= 4
    if i == 0:
        return [raw("RawInline", r"\proofsources{[")] + items + [raw("RawInline", "]}")]
    if i >= 2 and items[i-1]["t"] in ("Space", "SoftBreak") and (
        (items[i-2]["t"] == "Str" and items[i-2]["c"].endswith((".", "?", "!")))
        or (items[i-2]["t"] == "Math" and items[i-2]["c"][0]["t"] == "DisplayMath")
    ):
        return items[:i] + [raw("RawInline", r"\proofsources{[")] + items[i:] + [raw("RawInline", "]}")]
    return items


def transform_links(blocks, part, headers, revision):
    for item in walk(blocks):
        kind, value = item["t"], item.get("c")
        if kind == "Link":
            url = urlsplit(value[2][0])
            if url.scheme or url.netloc:
                continue
            source = (PAPER / unquote(url.path)).resolve() if url.path else PAPER / f"{part}.md"
            if source.parent == PAPER and source.stem in PARTS and source.suffix == ".md":
                target = headers[source.stem].get(url.fragment)
                if not target and url.fragment in {f"{tag}-{n}" for tag in ("theorem", "figure") for n in range(1, 4)}:
                    target = url.fragment
                if not target:
                    raise ValueError(f"Missing internal paper anchor {value[2][0]}")
                value[2][0] = "#" + target
                continue
            if not source.is_file():
                raise ValueError(f"Missing linked file {source}")
            path = source.relative_to(ROOT).as_posix()
            suffix = "#" + url.fragment if url.fragment else ""
            value[2][0] = REPOSITORY + revision + "/" + quote(path, safe="/") + suffix
            if part == "statement-audit" and source.suffix == ".lean" and url.fragment:
                match = re.fullmatch(r"L([1-9]\d*)(?:-L([1-9]\d*))?", url.fragment)
                if not match:
                    raise ValueError(f"Invalid Lean line locator {url.fragment}")
                span = match[1] + ("--" + match[2] if match[2] else "")
                loc_file = (source.relative_to(ROOT).as_posix()
                            if source.parent.name in ("Challenge", "Solution")
                            else source.name)
                label = plain(value[1])
                value[1] = [raw("RawInline", break_identifier(label)), node("Space", []),
                            raw("RawInline", r"\locator{" + break_identifier(loc_file) + ":" + span + "}")]
        elif kind in ("Para", "Plain") and part != "statement-audit":
            item["c"] = source_notes(linkify_mentions(value))
        elif kind == "Math" and value[0]["t"] == "DisplayMath":
            # Two independent limits in Theorem 3 share a display in Markdown.
            # Stack them on the narrower print measure without changing either.
            if r"\kappa_{\rm mir}^{\rm const}(N)\longrightarrow" in value[1] and r"\qquad" in value[1]:
                value[1] = r"\begin{gathered}" + value[1].replace(r"\qquad", r"\\") + r"\end{gathered}"
        elif kind == "Table":
            cols = value[2]
            if len(cols) != 2:
                raise ValueError("Expected two audit table columns")
            for (_, width), ratio in zip(cols, (0.22, 0.78)):
                width.update(node("ColWidth", ratio))


def wrap_theorems(blocks):
    starts = [i for i,b in enumerate(blocks) if b["t"] == "Header" and
              plain(b["c"][2]).startswith("Theorem ")]
    if len(starts) != 3:
        raise ValueError("The introduction must contain exactly three numbered theorem statements")
    for i in reversed(starts):
        heading = blocks[i]["c"]
        title = re.fullmatch(r"Theorem ([1-3])\. (.+)", plain(heading[2]))
        if not title:
            raise ValueError(f"Malformed theorem title {heading[2]}")
        j = i + 1
        while j < len(blocks) and blocks[j]["t"] not in ("Header", "Div"):
            if blocks[j]["t"] == "Para" and plain(blocks[j]["c"]).startswith(("To define the coefficient,", "The constant target therefore")):
                break
            j += 1
        attr = [heading[1][0], ["headline-theorem"], [["number", title[1]], ["title", title[2]]]]
        blocks[i:j] = [node("Div", [attr, blocks[i+1:j]])]


def manuscript(pandoc, attachment_size, revision):
    docs, headers = {}, {}
    for part in PARTS:
        doc = json.loads(subprocess.check_output([pandoc, "--from=markdown+gfm_auto_identifiers", "--to=json",
                                                 part + ".md"], cwd=PAPER))
        docs[part] = doc
        headers[part] = {"": part}
        for block in doc["blocks"]:
            if block["t"] == "Header":
                level, attr, _ = block["c"]
                original = attr[0]
                attr[0] = part if level == 1 else part + "--" + original
                headers[part][original] = attr[0]
                if part == "manuscript":
                    block["c"][0] -= 1
            elif block["t"] == "Div":
                attr = block["c"][0]
                if attr[0]:
                    original = attr[0]
                    attr[0] = part + "--" + original
                    headers[part][original] = attr[0]
    doc = docs["manuscript"]
    intro = doc["blocks"]
    title = intro.pop(0)["c"][2]
    meta = doc["meta"]
    meta["title"] = node("MetaInlines", title)
    text_title = "".join(i["c"] if i["t"] == "Str" else i["c"][1] if i["t"] == "Math" else " " for i in title)
    meta["plain-title"] = node("MetaString", text_title)
    meta["author"] = label_paragraph(intro, "Author")
    meta["abstract"] = label_paragraph(intro, "Abstract.")
    meta["attachment-size"] = node("MetaString", str(attachment_size))
    meta["link-citations"] = node("MetaBool", True)
    wrap_theorems(intro)
    combined = []
    for part in PARTS:
        blocks = docs[part]["blocks"]
        transform_links(blocks, part, headers, revision)
        if part == "manuscript":
            combined.append(raw("RawBlock", r"\phantomsection\label{manuscript}"))
        if part == "numerical-appendix":
            combined.extend([raw("RawBlock", r"\section*{References}\label{references}"), node("Div", [["refs", [], []], []]),
                             raw("RawBlock", r"\clearpage\appendix")])
        combined.extend(blocks)
    doc["blocks"] = combined
    return doc


def build(directory, args):
    directory.mkdir(parents=True, exist_ok=True)
    attachment = directory / "proof-sources.zip"
    write_attachment(attachment)
    manifest = json.loads((PAPER / "source-revision.json").read_text())
    if manifest["repository"] + "/blob/" != REPOSITORY:
        raise ValueError("Unexpected source repository in the release manifest")
    revision = args.revision or manifest["revision"]
    if revision != "main" and not re.fullmatch(r"[a-f0-9]{40}", revision):
        raise ValueError("Expected 'main' or a full source commit hash")
    pandoc = os.environ.get("PANDOC", "pandoc")
    doc = manuscript(pandoc, attachment.stat().st_size, revision)
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE="1", TZ="UTC", LC_ALL="C")
    for png in sorted((PAPER / "figures").glob("*.png")):
        (directory / "figures").mkdir(exist_ok=True)
        shutil.copyfile(png, directory / "figures" / png.name)
    subprocess.run([pandoc, "--from=json", "--to=latex-smart", "--standalone", "--number-sections", "--wrap=none",
                    "--citeproc", "--bibliography=references.bib", "--lua-filter=print.lua", "--template=print.tex",
                    "--fail-if-warnings", "-o", str(directory / "paper.tex")], input=json.dumps(doc), text=True,
                   cwd=PAPER, env=env, check=True)
    # Pandoc 3.10 emits a sentinel for captionless longtables. The longtable
    # package needs a real counter to generate a distinct PDF table anchor.
    tex = directory / "paper.tex"
    tex.write_text(tex.read_text().replace(r"\def\LTcaptype{none}", r"\def\LTcaptype{table}"))
    if args.prepare_only:
        return
    engine = os.environ.get("PDFLATEX", "pdflatex")
    # Longtables and page references settle on the third pass on a clean tree.
    for _ in range(3):
        result = subprocess.run([engine, "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
                                 "-file-line-error", "paper.tex"], cwd=directory, env=env, capture_output=True)
        if result.returncode:
            raise RuntimeError(result.stdout.decode(errors="replace")[-3000:])
    log = (directory / "paper.log").read_text(errors="replace")
    if re.search(r"Missing character:|undefined (?:references|citations)|multiply-defined labels|destination with the same identifier|Rerun to get cross-references right", log):
        raise ValueError("Glyphs, PDF destinations or references failed verification in paper.log")
    from pypdf import PdfReader
    pdf = directory / "paper.pdf"
    reader = PdfReader(pdf)
    if reader.attachments.get(attachment.name) != [attachment.read_bytes()] or reader.metadata.author != "Zach Conn":
        raise ValueError("Proof source attachment or author differs from the manuscript")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    if args.output.resolve() != pdf.resolve():
        shutil.copyfile(pdf, args.output)
    print(f"{len(reader.pages)} pages, {pdf.stat().st_size:,} bytes: {args.output}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build-dir", type=Path, help="keep the standalone TeX source, figures, attachment, PDF and logs")
    p.add_argument("--output", type=Path, default=PAPER / "paper.pdf")
    p.add_argument("--revision", help="override the pinned release source revision for a working-tree preview")
    p.add_argument("--prepare-only", action="store_true", help="stage the standalone source without running pdfTeX")
    args = p.parse_args()
    if args.prepare_only and not args.build_dir:
        p.error("--prepare-only requires --build-dir")
    if args.build_dir:
        build(args.build_dir.resolve(), args)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            build(Path(tmp), args)


if __name__ == "__main__":
    main()
