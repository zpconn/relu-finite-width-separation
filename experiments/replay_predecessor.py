"""Replay the published width, refinement and control trajectories and compare all seven CSVs."""

import argparse
import csv
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from predecessor_path import predecessor_checkout


FILES = (
    "width-runs",
    "width-refinement",
    "control-runs",
    "width-summary",
    "width-trends",
    "width-local-exponents",
    "control-summary",
)
ORIGINAL_SHA = "94fc8b8b38da4870f58f848d8eaa2d6a8199f45fc8bc423f635367c11a2d92e7"

PINNED_INPUTS = {
    "grouped_solver.cpp": "efd9a2e82cd009137221ef5923cf0cf57eb15bd738c68e75da84ab07dbed0007",
    "width_sweep.py": "b01395229328b2d09bb8fccf0a430f84af847eecca905c394b41b6b504243a98",
    "paired_flows.py": "5dd4d519b1002bb38337ccf9c36be00e81700b6f53447014f61fc96f037b4e85",
    "sweep_summary.py": "68bccb0a47e7ea04fd2d9680beaddeab3074291bdc2f11bb82a63a6257f3d573",
    "check_solver.py": "6409900fd8977a1f314f6b00c92e6d4c9ea63dbed0870c53dae9d79599fc28bd",
    "paired-runs.csv": "0fc9fff87505049f61b26b950e3ef64f3f92053c05f5acafe94090a08261366e",
}


def check_inputs(source):
    for name, expected in PINNED_INPUTS.items():
        if hashlib.sha256((source / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Predecessor source digest mismatch: {name}")


def audit(source, produced, output):
    rows = []
    for stem in FILES:
        name = stem + ".csv"
        a, b = (base / name for base in (source, produced))
        digest = hashlib.sha256(b.read_bytes()).hexdigest()
        if a.read_bytes() != b.read_bytes() or (stem == "width-runs" and digest != ORIGINAL_SHA):
            raise ValueError(f"Predecessor mismatch: {name}")
        with b.open() as stream:
            rows.append(dict(filename=name, rows=sum(1 for _ in csv.DictReader(stream)), sha256=digest))
    with output.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--release", type=Path, help="pinned layer-rate-bias checkout (default: CIRCLE_PREDECESSOR or sibling checkout)")
    p.add_argument("--output", type=Path, default=Path(__file__).resolve().parent / "results-next/predecessor-replay.csv")
    p.add_argument("--verify-dir", type=Path, help="check CSVs from an already completed replay")
    p.add_argument("--workers", type=int, default=8)
    args = p.parse_args()
    source = predecessor_checkout(args.release) / "layer-rates"
    check_inputs(source)
    if args.verify_dir:
        audit(source, args.verify_dir, args.output)
        return
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = {
            **os.environ,
            "OPENBLAS_NUM_THREADS": "1",
            "OMP_NUM_THREADS": "1",
            "MKL_NUM_THREADS": "1",
            "MPLBACKEND": "Agg",
            "MPLCONFIGDIR": str(work / "matplotlib"),
        }

        def run(*words):
            subprocess.run([str(v) for v in words], check=True, env=env)

        library = work / "solver.so"
        run(
            "g++", "-O3", "-std=c++17", "-shared", "-fPIC", source / "grouped_solver.cpp", "-o", library
        )
        for section, stem in (
            ("width", "width-runs"),
            ("refinement", "width-refinement"),
            ("controls", "control-runs"),
        ):
            run(
                sys.executable,
                source / "width_sweep.py",
                "--library",
                library,
                "--section",
                section,
                "--workers",
                args.workers,
                "--output",
                work / (stem + ".csv"),
            )
        run(sys.executable, source / "sweep_summary.py", "--input-dir", work, "--output-dir", work)
        shutil.copyfile(source / "paired-runs.csv", work / "paired-runs.csv")
        run(sys.executable, source / "check_solver.py", "--library", library, "--data-dir", work)
        audit(source, work, args.output)


if __name__ == "__main__":
    main()
