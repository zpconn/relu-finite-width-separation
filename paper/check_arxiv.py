#!/usr/bin/env python3
"""Build or independently check the standalone LaTeX archive and its embedded Lean sources."""

import argparse
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from proof_attachment import MANIFEST, checksum_manifest, digest, read_zip, verify_files, zip_files

PAPER = Path(__file__).resolve().parent
FIGURES = ("activation-separation.png", "calibration.png", "signed-gaussian.png")
STAGED = ("paper.tex", "proof-sources.zip", *("figures/" + name for name in FIGURES))
EXTRA = ("00README.json", "arxiv-metadata.txt", "SOURCE-README.md")
EPOCH = "1783814400"


def metadata(manuscript):
    title = re.search(r"^# (.+)$", manuscript, re.MULTILINE)
    author = re.search(r"^\*\*Author\*\* (.+)$", manuscript, re.MULTILINE)
    abstract = re.search(r"^\*\*Abstract\.\*\* (.+)$", manuscript, re.MULTILINE)
    if not (title and author and abstract):
        raise ValueError("The paper title, author or abstract is absent")
    return (f"Title\n{title[1]}\n\nAuthors\n{author[1]}\n\nAbstract\n{abstract[1]}\n").encode()


def check_contents(files):
    diff = set(files) ^ set(STAGED + EXTRA + (MANIFEST,))
    if diff:
        raise ValueError(f"Unexpected source archive contents: {sorted(diff)}")
    if files[MANIFEST] != checksum_manifest({n: b for n, b in files.items() if n != MANIFEST}):
        raise ValueError("The typesetting archive differs from its SHA256SUMS")
    config = json.loads(files["00README.json"])
    usages = {s["filename"]: s["usage"] for s in config["sources"]}
    if config["process"]["compiler"] != "pdflatex" or usages != {"paper.tex": "toplevel", "proof-sources.zip": "include"}:
        raise ValueError("The TeX engine, top-level source or embedded supplement changed")
    if b"\\documentclass" not in files["paper.tex"] or b"amsart" not in files["paper.tex"]:
        raise ValueError("Expected a standalone AMS article")
    for name in FIGURES:
        if not files["figures/" + name].startswith(b"\x89PNG\r\n\x1a\n"):
            raise ValueError(f"Invalid figure: {name}")
    proof = read_zip(BytesIO(files["proof-sources.zip"]))
    for name in FIGURES:
        if files["figures/" + name] != proof["paper/figures/" + name]:
            raise ValueError(f"Printed figure differs from the reproducible supplement: {name}")
    return verify_files(proof)


def pack(stage, output):
    files = {n: (stage / n).read_bytes() for n in STAGED}
    for name in STAGED[1:]:
        if files[name] != (PAPER / name).read_bytes():
            raise ValueError(f"Staged {name} differs from the current publication artifact")
    files.update({n: (PAPER / n).read_bytes() for n in EXTRA})
    if files["arxiv-metadata.txt"] != metadata((PAPER / "manuscript.md").read_text()):
        raise ValueError("arxiv-metadata.txt differs from the current title, author or abstract")
    files[MANIFEST] = checksum_manifest(files)
    proof = check_contents(files)
    zip_files(output, files)
    print(f"Packed {output.name} ({output.stat().st_size:,} bytes); verified {proof}", flush=True)


def check_pdf(path, supplement):
    from pypdf import PdfReader

    doc = PdfReader(path, strict=True)
    attachments = list(doc.attachment_list)
    if len(attachments) != 1 or attachments[0].name != "proof-sources.zip" or attachments[0].content != supplement:
        raise ValueError(f"{path}: expected the exact source archive as the sole proof attachment")
    if not doc.pages:
        raise ValueError(f"{path}: empty PDF")
    return len(doc.pages)


def isolated_build(files, directory):
    for name, data in files.items():
        target = directory / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE="1", TZ="UTC", LC_ALL="C")
    # Keep TeX's default package paths; do not inherit custom project input paths.
    for key in ("TEXINPUTS", "BIBINPUTS", "BSTINPUTS", "TEXMFOUTPUT"):
        env.pop(key, None)
    print(subprocess.check_output(["pdflatex", "--version"], text=True).splitlines()[0], flush=True)
    for _ in range(2):
        run = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
                              "-file-line-error", "-recorder", "paper.tex"], cwd=directory, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(run.stdout.decode(errors="replace")[-5000:])
    log = (directory / "paper.log").read_text(errors="replace")
    if re.search(r"undefined (?:references|citations)|Missing character:|Rerun to get|Label\(s\) may have changed", log, re.I):
        raise ValueError("Missing characters or unresolved references in extracted paper")
    # Check that compilation consumed no files from the source repository.
    for line in (directory / "paper.fls").read_text(errors="replace").splitlines():
        if line.startswith("INPUT "):
            path = (directory / line.removeprefix("INPUT ")).resolve()
            if not path.is_relative_to(directory) and path.is_relative_to(PAPER.parent):
                raise ValueError(f"The extracted paper used an unstaged repository file: {path}")
    return directory / "paper.pdf"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", nargs="?", type=Path, default=PAPER / "paper-sources.zip")
    parser.add_argument("--pack", action="store_true", help="create the source archive before checking it")
    parser.add_argument("--stage", type=Path, help="use an existing standalone build directory with --pack")
    parser.add_argument("--reference", type=Path, help="require byte equality with this PDF after recompilation")
    parser.add_argument("--preview", type=Path, help="check an existing PDF attachment instead of recompiling")
    args = parser.parse_args()
    if args.stage and not args.pack:
        parser.error("--stage requires --pack")
    if args.preview and args.reference:
        parser.error("--preview and --reference describe different checks")
    if args.pack:
        if args.stage:
            pack(args.stage, args.archive)
        else:
            with tempfile.TemporaryDirectory(prefix="circle-tex-stage-") as tmp:
                stage = Path(tmp)
                subprocess.run([sys.executable, str(PAPER / "build_pdf.py"), "--build-dir", stage, "--prepare-only"], check=True)
                pack(stage, args.archive)
    files = read_zip(args.archive)
    print("Verified", check_contents(files), flush=True)
    with tempfile.TemporaryDirectory(prefix="circle-tex-isolated-") as tmp:
        pdf = args.preview or isolated_build(files, Path(tmp))
        pages = check_pdf(pdf, files["proof-sources.zip"])
        if args.reference and pdf.read_bytes() != args.reference.read_bytes():
            raise ValueError(f"Rebuilt PDF differs from {args.reference}")
        print(f"{pages} pages; PDF SHA-256 {digest(pdf.read_bytes())}")
    print(f"Source ZIP SHA-256 {digest(args.archive.read_bytes())}\nProof ZIP SHA-256 {digest(files['proof-sources.zip'])}")


if __name__ == "__main__":
    main()
