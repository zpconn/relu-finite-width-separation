#!/usr/bin/env python3
"""Create the deterministic proof attachment or verify it offline after extraction."""

import argparse
import ast
from collections import Counter
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

PAPER = Path(__file__).resolve().parent
ROOT = PAPER.parent
PROOF_COMMIT = "8774aedb490d70197c54f84058ae6f4cc7a4d7a1"
PREDECESSOR = "5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895"
DEFAULT_PREDECESSOR = ROOT.parent / "white-box-undetectable-structure/release/layer-rate-bias"
REPORT = "formal/verification-1b"
RECEIPT_SHA = "5d580f512feebc9e69634ce4760a32bda3dd6f26967b43ce9cae6a234e3e5186"
LEDGER_SHA = "a0ca9716069eeb6c7cfd52bf820e6432e596c669b801d991d1a7e701b379155b"
BUILD_SHA = "5c5fc54a75cdbd5c337a5d3c27bccc43d9510126996a1d30f4ea7551f16a69bf"
MANIFEST = "SHA256SUMS"
DATA_MANIFESTS = {
    "archive.sha256": (162, "c9a8fa85651e814609ba85f07c103a2458c5bb8eaa0797dc6e6dbea985695237"),
    "archive-next.sha256": (83, "3b118f26ed3ac31888485f58b0bb8990cddcc9de037caec41f082aa8526ab7f4"),
}
COHORT_TABLES = (
    "n3-width-2b.csv", "n3-width-2b-h512.csv", "n3-width-2b-h1024.csv", "n3-width-2b-reductions.csv",
    "n3-2b-calibration.csv", "n3-2b-gate.csv", "n3-2b-endpoint-bounds.csv",
    "n3-2b-reduction-differences.csv", "n3-2b-termination.csv",
)
PLOTS = ("activation-separation", "calibration", "signed-gaussian")
REPLAY = f"""# Proof sources and replay

The 1B replay at source commit {PROOF_COMMIT} covers all 217 project
modules in formal/ and the 48 pinned modules in predecessor/formal/. The
archived receipt records a SHA-256 digest for each module, the compiler and
both checkers, nine dependency revisions and the closed proof export. The
export is regenerated from source by the verifier. Each declaration and
its axiom dependencies appear in formal/verification-1b/declarations.tsv.
The 775,217,211-byte proof stream has SHA-256
9c797b620ba8b2c378cd194e5804be19c32a444c8571cb7abedeb0ed022bcf9b.

After extracting this entire ZIP, run the following commands from its root.

    python3 check_proof.py --verify .
    sha256sum -c SHA256SUMS

The first command checks the accepted receipt and declaration inventory,
all 265 source digests, the nine package revisions, both checker logs and
the declaration links in paper/statement-audit.md. It also checks the
archived numerical tables against both release manifests and the bibliography
against the paper's recorded reference checks. It uses only Python's
standard library and works offline.

To independently replay both Lean kernels, install Python 3.11 or later,
Git and elan. Retrieve the predecessor checkout and the revisions in its
Lake manifest. Git and Lake require access to any missing dependencies.

    git clone https://github.com/zpconn/layer-rate-bias.git replay-predecessor
    git -C replay-predecessor checkout --detach {PREDECESSOR}
    (cd replay-predecessor/formal && lake exe cache get)
    python3 formal/verify.py --predecessor replay-predecessor --report replay-results

Run these comparisons in the extracted root after the replay.

    diff formal/verification-1b/declarations.tsv replay-results/declarations.tsv
    diff formal/verification-1b/receipt.json replay-results/receipt.json

Use --checker-workers 1 on the verifier command for sequential checkers. The
receipt identifies the Linux tool binaries of the published replay. A
platform change can change their binary digests. See the checkout's formal
README for installation details. The predecessor's Apache license accompanies
its sources. The standalone typesetting bundle is paper-sources.zip.

## Reproduce the figures and inspect the calibration

The paper/ and experiments/ directories preserve the original publication
paths. From the extracted root, run the following command with Python 3
and Matplotlib 3.10.8, NumPy 2.4.4 and Pillow 13.0.0.

    python3 paper/figures.py --check

The script reads its ten named CSV inputs, renders all three figures with Agg,
and compares each PNG byte for byte. experiments/results-next/n3-width-2b.csv,
n3-width-2b-h512.csv and n3-width-2b-h1024.csv contain the 384 / 48 / 24
raw rate-by-seed endpoint rows for the three nested step sizes. The accompanying
n3-2b-calibration.csv and n3-2b-gate.csv contain the three-width fits and the
registered sensitivity decision. The reduction differences, termination and
endpoint-bound tables document its numerical widening. The two original release
manifests cover 162 and 83 tables and artifacts respectively. check_proof.py
hash-checks every included CSV against them. Bibliographic entries and claim
checks are in paper/references.bib and paper/references-check.md.
"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_name(name):
    path = PurePosixPath(name)
    if (not path.parts or path.is_absolute() or name != path.as_posix() or ".." in path.parts
            or "\\" in name or any(ord(c) < 32 for c in name)):
        raise ValueError(f"Invalid archive member {name!r}")


def zip_files(path, files):
    """Write a deterministic ZIP with stable member order and file attributes."""
    path = Path(path)
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=path.name + ".", delete=False) as tmp:
        staged = Path(tmp.name)
    try:
        with ZipFile(staged, "w") as archive:
            for name, data in sorted(files.items()):
                check_name(name)
                member = ZipInfo(name, (1980, 1, 1, 0, 0, 0))
                member.create_system = 3
                member.external_attr = 0o100644 << 16
                archive.writestr(member, data, compress_type=ZIP_DEFLATED, compresslevel=9)
        staged.chmod(0o644)
        staged.replace(path)
    finally:
        staged.unlink(missing_ok=True)


def read_zip(path):
    with ZipFile(path) as archive:
        items = archive.infolist()
        if len({i.filename for i in items}) != len(items):
            raise ValueError("Duplicate archive member")
        for item in items:
            check_name(item.filename)
            if item.is_dir() or item.external_attr >> 28 not in (0, 8):
                raise ValueError(f"Expected a regular file at {item.filename}")
        return {item.filename: archive.read(item) for item in items}


def checksum_manifest(files):
    return "".join(f"{digest(data)}  {name}\n" for name, data in sorted(files.items())).encode()


def check_audit(text, ledger, files):
    """Match each linked source line to its qualified name in the kernel ledger."""
    entries = {(row[0], row[2]): row[4] for row in ledger}
    anchors = re.findall(r"\[([^\]]+)\]\(\.\./formal/(\w+)\.lean#L(\d+)(?:-L(\d+))?\)", text)
    for label, module, start_s, end_s in anchors:
        name = label.removeprefix("CircleFiniteWidth.")
        if name.startswith(("Headline", "Smooth", "ReLU", "ActivationBands.", "CounterModel.")):
            name = "CircleFiniteWidth." + name
        if entries.get((module, name)) != "safe":
            raise ValueError(f"Statement audit names an unverified declaration: {label}")
        lines = files[f"formal/{module}.lean"].decode().splitlines()
        n = int(start_s)
        end_n = int(end_s) if end_s else n
        suffix = name.rsplit(".", 1)[-1]
        position = rf"\b(?:def|theorem|lemma|structure|inductive|abbrev)\s+(?:\w+\.)*{re.escape(suffix)}\b"
        if not (1 <= n <= end_n <= len(lines) and re.search(position, lines[n - 1])):
            raise ValueError(f"Statement audit line differs: {label} at {module}.lean:{n}")
    if not anchors or len(anchors) != len(re.findall(r"\.\./formal/\w+\.lean#L\d+(?:-L\d+)?\)", text)):
        raise ValueError("A statement-audit anchor is missing or has unexpected syntax")
    return len(anchors)



def evidence_names(figure_script):
    tree = ast.parse(figure_script)
    inputs = set()
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call) or not isinstance(node.func, ast.Name) or node.func.id != "table":
            continue
        if len(node.args) != 1 or not isinstance(node.args[0], ast.Constant):
            raise ValueError("Expected a literal released table path in the figure renderer")
        path = node.args[0].value
        check_name(path)
        inputs.add(path)
    if len(inputs) != 10:
        raise ValueError(f"Expected ten data inputs to the three publication figures, found {len(inputs)}")
    return inputs | {"results-next/" + name for name in COHORT_TABLES}


def check_evidence(files):
    published = {}
    for name, (count, expected) in DATA_MANIFESTS.items():
        blob = files["experiments/" + name]
        lines = blob.decode().splitlines()
        if digest(blob) != expected or len(lines) != count:
            raise ValueError(f"Unexpected original evidence manifest: {name}")
        for line in lines:
            checksum, path = line.split(maxsplit=1)
            check_name(path)
            published[path] = checksum
    evidence = evidence_names(files["paper/figures.py"])
    for path in evidence:
        if digest(files["experiments/" + path]) != published[path]:
            raise ValueError(f"Numerical evidence differs from release manifests: {path}")
    archive_tables = {n.removeprefix("experiments/") for n in files if n.endswith(".csv")}
    if archive_tables != evidence:
        raise ValueError("The supplement's numerical evidence set differs from its figure and cohort tables")
    bib_keys = set(re.findall(rb"^@\w+\{([\w.-]+),", files["paper/references.bib"], re.M))
    checked = set(re.findall(rb"^\| `([\w.-]+)` \|", files["paper/references-check.md"], re.M))
    if not bib_keys or bib_keys != checked:
        raise ValueError("Published bibliography and claim-check table use different keys")
    if files["LICENSE.predecessor"] != files["predecessor/LICENSE"]:
        raise ValueError("The predecessor license differs from the pinned checkout")
    return len(evidence)


def verify_files(files, *, check_manifest=True):
    if check_manifest:
        payload = {n: b for n, b in files.items() if n != MANIFEST}
        if files[MANIFEST] != checksum_manifest(payload):
            raise ValueError("A proof archive member differs from SHA256SUMS")
    receipt = files[f"{REPORT}/receipt.json"]
    ledger = files[f"{REPORT}/declarations.tsv"]
    if digest(receipt) != RECEIPT_SHA or digest(ledger) != LEDGER_SHA:
        raise ValueError("The proof receipt or declaration ledger differs from the accepted replay")
    r = json.loads(receipt)
    sources = r["source_sha256"]
    roots = set(r["roots"])
    if r["predecessor_sha"] != PREDECESSOR or set(r["compiled_modules"]) != set(sources):
        raise ValueError("Inconsistent source closure")
    for mod, expected in sources.items():
        prefix = "" if mod in roots else "predecessor/"
        if digest(files[f"{prefix}formal/{mod}.lean"]) != expected:
            raise ValueError(f"Proof source differs from the kernel receipt: {mod}")
    if sum(name.endswith(".lean") for name in files) != r["audited_sources"]:
        raise ValueError("Proof archive contains missing or extra Lean sources")
    for name, key in (("formal/verify.py", "audit_program_sha256"),
                      ("predecessor/formal/verify.py", "predecessor_audit_program_sha256"),
                      ("predecessor/formal/lake-manifest.json", "mathlib_manifest_sha256")):
        if digest(files[name]) != r[key]:
            raise ValueError(f"{name} differs from the replay")
    if digest(files["formal/build.py"]) != BUILD_SHA:
        raise ValueError("build.py differs from the audited project commit")
    packages = json.loads(files["predecessor/formal/lake-manifest.json"])["packages"]
    if {p["name"]: p["rev"] for p in packages} != r["dependency_revisions"]:
        raise ValueError("Dependency revisions differ from the replay")
    for prefix in ("", "predecessor/"):
        if files[prefix + "formal/lean-toolchain"].decode().strip() != r["toolchain"]:
            raise ValueError("Unexpected Lean toolchain")
    rows = [line.split("\t") for line in ledger.decode().splitlines()]
    if Counter(row[1] for row in rows) != r["declarations_by_kind"]:
        raise ValueError("Declaration counts disagree with receipt")
    if any(row[4] != "safe" for row in rows) or len(rows) != r["checked_declarations"]:
        raise ValueError("Declaration safety or count disagrees with receipt")
    for checker in r["checkers"]:
        if files[f"{REPORT}/{checker}.log"].strip() != b"Lean default kernel accepts the solution":
            raise ValueError(f"Incomplete {checker} acceptance log")
    anchors = check_audit(files["paper/statement-audit.md"].decode(), rows, files)
    evidence = check_evidence(files)
    return f"{len(sources)} Lean sources, {len(rows)} declarations, {anchors} audit anchors, {evidence} released CSVs"


def write_attachment(path, predecessor=None):
    pred = Path(predecessor or os.environ.get("CIRCLE_PREDECESSOR", DEFAULT_PREDECESSOR)).resolve()
    rev = subprocess.check_output(["git", "-C", pred, "rev-parse", "HEAD"], text=True).strip()
    if rev != PREDECESSOR:
        raise ValueError(f"Expected predecessor {PREDECESSOR}, found {rev}")
    files = {f"{REPORT}/{name}": (ROOT / REPORT / name).read_bytes()
             for name in ("receipt.json", "declarations.tsv", "leanchecker.log", "leanchecker-paranoid.log")}
    r = json.loads(files[f"{REPORT}/receipt.json"])
    roots = set(r["roots"])
    for mod in r["compiled_modules"]:
        local = mod in roots
        name = f"formal/{mod}.lean"
        files[name if local else f"predecessor/{name}"] = ((ROOT if local else pred) / name).read_bytes()
    for name in ("formal/build.py", "formal/verify.py", "formal/lean-toolchain", "paper/statement-audit.md"):
        files[name] = (ROOT / name).read_bytes()
    for name in ("LICENSE", "formal/verify.py", "formal/lean-toolchain", "formal/lake-manifest.json", "formal/lakefile.toml"):
        files[f"predecessor/{name}"] = subprocess.check_output(["git", "-C", pred, "show", PREDECESSOR + ":" + name])
    for name in ("LICENSE.predecessor", "paper/references.bib", "paper/references-check.md", "paper/figures.py",
                 *("paper/figures/" + plot + ".png" for plot in PLOTS),
                 *("experiments/" + name for name in DATA_MANIFESTS)):
        files[name] = (ROOT / name).read_bytes()
    for name in evidence_names(files["paper/figures.py"]):
        name = "experiments/" + name
        files[name] = (ROOT / name).read_bytes()
    files["REPLAY.md"] = REPLAY.encode()
    files["check_proof.py"] = Path(__file__).read_bytes()
    files[MANIFEST] = checksum_manifest(files)
    result = verify_files(files)
    zip_files(path, files)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=PAPER / "proof-sources.zip")
    parser.add_argument("--predecessor", type=Path)
    parser.add_argument("--verify", type=Path, metavar="ZIP_OR_EXTRACTED_DIR")
    args = parser.parse_args()
    if args.verify:
        if args.verify.is_dir():
            root = args.verify
            names = [line.split("  ", 1)[1] for line in (root / MANIFEST).read_text().splitlines()]
            for n in names:
                check_name(n)
            files = {n: (root / n).read_bytes() for n in names + [MANIFEST]}
        else:
            files = read_zip(args.verify)
        print("Verified", verify_files(files))
    else:
        print("Packaged", write_attachment(args.output, args.predecessor), "in", args.output)


if __name__ == "__main__":
    main()
