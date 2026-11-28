"""Rebuild the Tier 1 and predecessor source closure and replay every safe declaration twice."""

import argparse
from collections import Counter
import concurrent.futures
import csv
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from build import FORMAL, PIN, TOOLCHAIN, configuration, imports

TIER = (
    "ActivationBands",
    "CounterFlow",
    "CounterRadial",
    "CounterExpectation",
    "MirrorParity",
    "ClarkeKink",
    "KappaPositive",
)

# Check the mathematical exit criteria independently of the number of declarations
# a change adds or removes in any particular file.
CAPSTONES = {
    "ReLUClarkeExperiment": (
        "CircleFiniteWidth.ReLUClarkeExperiment.exists_selection",
        "CircleFiniteWidth.ReLUClarkeExperiment.every_seed_endpoint",
        "CircleFiniteWidth.ReLUClarkeExperiment.integrable_contrast",
    ),
    "ReLUUniformTracking": (
        "CircleFiniteWidth.ReLUUniformTracking.tight",
        "CircleFiniteWidth.ReLUUniformTracking.typicalSet_failure",
    ),
    "ReLUStaticCentering": (
        "CircleFiniteWidth.ReLUTubeProbability.centered_on_sampleGood",
    ),
    "ReLURadialMajorant": (
        "CircleFiniteWidth.ReLUTubeProbability.radialMajorant_memLp",
    ),
    "ReLUBulk": (
        "CircleFiniteWidth.ReLUBulk.off_face_grid",
    ),
    "ReLUBulkExpectation": (
        "CircleFiniteWidth.ReLUBulkExpectation.double_mean",
    ),
    "ReLUFaceWindows": (
        "CircleReLUFaceStability.regular_convergence",
    ),
    "ReLUAllFixedMarks": (
        "CircleFiniteWidth.ReLUFixedMark.uniform_physical",
    ),
    "ReLUResonantFixedMark": (
        "CircleFiniteWidth.ReLUFixedMark.uniform_slow_center",
    ),
    "ReLUPreRelease": (
        "CircleFiniteWidth.ReLUPreRelease.physical_decomposition",
    ),
    "ReLUSectorCount": (
        "CircleFiniteWidth.ReLUSectorCount.mean_mark",
        "CircleFiniteWidth.ReLUSectorCount.low_count",
    ),
    "ReLUErlang": (
        "CircleFiniteWidth.ReLUErlang.squares_law",
        "CircleFiniteWidth.ReLUErlang.density_bound",
    ),
    "ReLUErlangPairs": (
        "CircleFiniteWidth.ReLUErlang.pair_exponential",
        "CircleFiniteWidth.ReLUErlang.grouped_exponentials",
    ),
    "ReLUConditional": (
        "CircleFiniteWidth.ReLUConditional.readouts_given_hidden",
    ),
    "ReLUResonanceProbability": (
        "CircleFiniteWidth.ReLUResonanceProbability.uniform_small_ball",
        "CircleFiniteWidth.ReLUResonanceProbability.perturbed_vanishing_ball",
    ),
    "ReLUPreReleaseMoving": (
        "CircleFiniteWidth.ReLUPreReleaseReduction.moving_probability",
    ),
    "ReLUPreReleaseCancellation": (
        "CircleFiniteWidth.ReLUPreReleaseTransfer.scoreSum_L1",
    ),
    "ReLUPhysicalRoots": (
        "CircleFiniteWidth.ReLUPhysicalRoots.physical_root_control",
        "CircleFiniteWidth.ReLUPhysicalRoots.roots_separate_of_prerelease",
    ),
    "ReLUThreeFluctuation": (
        "CircleFiniteWidth.ReLUThreeFluctuation.small_error",
        "CircleFiniteWidth.ReLUThreeFluctuation.distinct_roots",
    ),
    "ReLUTrappedModulus": (
        "CircleFiniteWidth.ReLUTrappedModulus.physical",
    ),
    "ReLUMarkedSplit": (
        "CircleFiniteWidth.ReLUSplitEvent.marked_split",
    ),
    "ReLUMixedCanonical": (
        "CircleFiniteWidth.ReLUMixedCanonical.canonical_selected",
        "CircleFiniteWidth.ReLUMixedCanonical.realizes",
        "CircleFiniteWidth.ReLUMixedCanonical.positive",
        "CircleFiniteWidth.ReLUMixedCanonical.normalized_limit",
    ),
    "KappaConstLimit": (
        "CircleConstKappa.physical_paired",
        "CircleConstKappa.paired_pos",
        "CircleConstKappa.paired_limit",
        "CircleConstKappa.normalized_limit",
        "CircleConstKappa.enclosure",
    ),
    "MirrorParity": (
        "MirrorParity.smooth_grid_parity",
        "MirrorParity.frozen_grid_parity",
        "MirrorParity.compact_flow_quadratic",
    ),
    "CounterexampleFlow": ("CircleFiniteWidth.Counterexample.actual_endpoint_infinite",),
    "HeadlineReLUComplete": (
        "CircleFiniteWidth.HeadlineReLU.coupled_law",
        "CircleFiniteWidth.HeadlineReLU.mixed_endpoint",
        "CircleFiniteWidth.HeadlineReLU.constant_endpoint",
        "CircleFiniteWidth.HeadlineReLU.separation",
        "CircleFiniteWidth.HeadlineReLU.common_split_event",
    ),
    "HeadlineReLU": (
        "CircleFiniteWidth.HeadlineReLU.populationReference_eq",
        "CircleFiniteWidth.HeadlineReLU.shortfall_eq",
        "CircleFiniteWidth.HeadlineReLU.coefficient_limits",
        "CircleFiniteWidth.HeadlineReLU.pure_sliding",
    ),
    "ReLUClarkeExperiment": (
        "CircleFiniteWidth.ReLUClarkeExperiment.exists_selection",
        "CircleFiniteWidth.ReLUClarkeExperiment.every_seed_endpoint",
        "CircleFiniteWidth.ReLUClarkeExperiment.integrable_contrast",
    ),
    "HeadlineSmooth": (
        "CircleFiniteWidth.HeadlineSmooth.smooth_law",
        "CircleFiniteWidth.HeadlineSmooth.frozen_law",
        "CircleFiniteWidth.HeadlineSmooth.frozen_every_seed",
        "CircleFiniteWidth.HeadlineSmooth.sharpness",
        "CircleFiniteWidth.HeadlineSmooth.physical",
        "CircleFiniteWidth.HeadlineSmooth.gap_of_positiveGram",
    ),
    "StrataEndpoint": (
        "CircleStrataEndpoint.live_clarke_endpoint",
        "CircleStrataEndpoint.frozen_clarke_endpoint",
    ),
    "StrataEndpointAudit": (
        "CircleStrataEndpointAudit.live_radius_mean",
        "CircleStrataEndpointAudit.measurable_endpoints",
        "CircleStrataEndpointAudit.exists_borel_endpoint_map",
        "CircleStrataEndpointAudit.uniform_circle_readout",
        "CircleStrataEndpointAudit.frozen_clarke_singleton",
        "CircleStrataEndpointAudit.euclidean_radius",
    ),
    "StrataFlowExistence": (
        "CircleStrataFlowExistence.exists_borel_global_clarke_flow",
        "CircleStrataFlowExistence.exists_borel_live",
    ),
    "ClarkeKink": (
        "CircleKink.sliding_integral",
        "CircleKink.oriented_gaussian_weight",
    ),
    "FiniteKappaRange": (
        "CircleFiniteCertificate.finite_mesh_rate_order",
        "CircleFiniteCertificate.finite_mixed_margin",
    ),
    "MixedTransport": (
        "CircleFiniteMesh.all_odd_positive",
        "CircleFiniteMesh.physical_limit",
        "CircleFiniteMesh.physical_limit_interval",
    ),
}


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def verify(predecessor, roots, report, workers, checker_workers):
    with tempfile.TemporaryDirectory(prefix="circle-tier1-replay-") as tmp:
        work = Path(tmp)
        pkg, stage, lib, bin_dir, env = configuration(predecessor, work / "build")
        pred = pkg.parent
        # No previously built project or predecessor object can enter this path.
        env["LEAN_PATH"] = os.pathsep.join(
            p for p in env["LEAN_PATH"].split(os.pathsep) if Path(p) != pkg / ".lake/build/lib/lean"
        )
        proof = work / "formal"
        proof.mkdir()
        logs = work / "receipt"
        logs.mkdir()
        sources = {}
        deps = {}
        revisions = {}

        def pinned(path):
            original = subprocess.check_output(
                ["git", "-C", pred, "show", PIN + ":" + str(path.relative_to(pred))]
            )
            if original != path.read_bytes():
                raise ValueError(f"Modified predecessor source {path}")

        for f in ("verify.py", "lake-manifest.json", "lean-toolchain"):
            pinned(pkg / f)
        spec = importlib.util.spec_from_file_location("predecessor_verify", pkg / "verify.py")
        old = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(old)
        for p in json.loads((pkg / "lake-manifest.json").read_text())["packages"]:
            path = pkg / ".lake/packages" / p["name"]
            revision = subprocess.check_output(
                ["git", "-C", path, "rev-parse", "HEAD"], text=True
            ).strip()
            if revision != p["rev"] or subprocess.check_output(
                ["git", "-C", path, "status", "--porcelain", "--untracked-files=no"]
            ):
                raise ValueError(f"Unpinned or modified package {path}")
            revisions[p["name"]] = revision

        def source(name):
            for directory in (FORMAL, pkg):
                path = directory / (name + ".lean")
                if path.is_file():
                    return path
            return None

        def collect(name):
            if name in sources:
                return
            p = source(name)
            if p is None:
                raise ValueError(f"Missing module {name}")
            if p.parent == pkg:
                pinned(p)
            plain = re.sub(r"/\-.*?\-/|--[^\n]*", "", p.read_text(), flags=re.S)
            if re.search(r"\b(sorry|admit|native_decide|sorryAx)\b", plain):
                raise ValueError(f"Unchecked declaration in {p}")
            sources[name] = p
            deps[name] = {m for m in imports(p) if source(m)}
            for m in deps[name]:
                collect(m)

        for name in roots:
            collect(name)
        for name, p in sources.items():
            shutil.copyfile(p, proof / (name + ".lean"))
        for rel in old.PROOF_DATA:
            path = pred / rel
            pinned(path)
            target = work / rel
            target.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(path, target)
        snapshots = {m: digest(proof / (m + ".lean")) for m in sources}

        def run(args, output):
            name = output.name
            print(f"Starting {name}", flush=True)
            started = time.monotonic()
            with output.open("wb") as fp:
                done = subprocess.run(args, cwd=proof, env=env, stdout=fp, stderr=subprocess.PIPE)
            if done.returncode:
                tail = (
                    output.read_text(errors="replace")[-7000:]
                    if output.stat().st_size < 1_000_000
                    else ""
                )
                raise RuntimeError(tail + "\n" + done.stderr.decode(errors="replace")[-7000:])
            if done.stderr:
                print(done.stderr.decode(errors="replace").strip(), flush=True)
            print(f"Finished {name} in {time.monotonic()-started:.1f}s", flush=True)

        def build(n):
            run(
                [bin_dir / "lean", "-DwarningAsError=true", "-o", lib / (n + ".olean"), n + ".lean"],
                work / (n + ".log"),
            )

        pending = set(sources)
        done = set()
        active = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            while pending or active:
                for n in sorted(pending.copy()):
                    if deps[n] <= done:
                        active[pool.submit(build, n)] = n
                        pending.remove(n)
                if not active:
                    raise ValueError(f"Cyclic import {pending}")
                for job in concurrent.futures.wait(
                    active, return_when=concurrent.futures.FIRST_COMPLETED
                )[0]:
                    job.result()
                    done.add(active.pop(job))
        mods = sorted(sources)
        # Legacy Lean modules cannot be imported from a module-system source file. The
        # latter requires `import all` to expose private declarations. Audit both formats.
        inventory_text = []
        for legacy in (False, True):
            group = [m for m in mods if bool(re.search(r"(?m)^module\s*$", sources[m].read_text())) != legacy]
            if not group:
                continue
            name = "LegacyInventory" if legacy else "ModuleInventory"
            program = old.make_inventory(group)
            if legacy:
                program = program.removeprefix("module\n").replace("import all ", "import ")
            (proof / (name+".lean")).write_text(program)
            output = work / (name+".tsv")
            run([bin_dir/"lean", "-DwarningAsError=true", name+".lean"], output)
            inventory_text.extend(output.read_text().splitlines())
        (logs/"declarations.tsv").write_text("\n".join(sorted(inventory_text))+"\n")
        declarations = list(csv.reader((logs / "declarations.tsv").open(), delimiter="\t"))
        export_roots = {}
        counts = Counter()
        unsafe = []
        if {r[0] for r in declarations} != set(mods):
            raise ValueError("Missing module inventory")
        if len({r[2] for r in declarations})!=len(declarations):raise ValueError("Duplicate declarations in inventory")
        for mod, kind, name, axioms, safety in declarations:
            if kind not in old.KINDS or set(filter(None, axioms.split(","))) - old.STANDARD:
                raise ValueError((name, kind, axioms))
            if safety == "unsafe" and kind == "definition":
                unsafe.append(name)
            elif safety == "safe":
                export_roots[name] = kind
            else:
                raise ValueError((name, kind, safety))
            counts[kind] += 1
        required = sorted(name for mod in mods for name in CAPSTONES.get(mod, ()))
        missing = [name for name in required if export_roots.get(name) != "theorem"]
        if missing:
            raise ValueError(f"Principal theorems missing from the safe proof inventory: {missing}")
        export = work / "proofs.ndjson"
        run([bin_dir / "leanexport", *mods, "--", *export_roots], export)
        axioms = old.check_export(export, export_roots)
        def replay(checker):
            run([bin_dir / checker, "--from-export", export], logs / (checker + ".log"))

        with concurrent.futures.ThreadPoolExecutor(max_workers=checker_workers) as pool:
            list(pool.map(replay, ("leanchecker", "leanchecker-paranoid")))
        if any(digest(p) != snapshots[m] for m, p in sources.items()):
            raise ValueError("A source changed during verification")
        receipt = dict(
            roots=sorted(roots),
            compiled_modules=mods,
            predecessor_sha=PIN,
            toolchain=TOOLCHAIN,
            dependency_revisions=revisions,
            source_sha256=snapshots,
            proof_export_sha256=digest(export),
            proof_export_bytes=export.stat().st_size,
            checked_declarations=len(export_roots),
            principal_theorems=required,
            audited_sources=len(mods),
            audit_program_sha256=digest(Path(__file__).resolve()),
            predecessor_audit_program_sha256=digest(pkg/"verify.py"),
            mathlib_manifest_sha256=digest(pkg/"lake-manifest.json"),
            tool_binary_sha256={n:digest(bin_dir/n) for n in ("lean","leanexport","leanchecker","leanchecker-paranoid")},
            declarations_by_kind=dict(counts),
            allowed_axioms=axioms,
            unsafe_compiler_helpers=unsafe,
            checkers=["leanchecker", "leanchecker-paranoid"],
        )
        (logs / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        report.mkdir(parents=True, exist_ok=True)
        for path in logs.iterdir():
            shutil.copyfile(path, report / path.name)
        print(f"Verified {len(export_roots)} declarations from {len(mods)} modules.", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--predecessor", type=Path)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--checker-workers", type=int, choices=(1, 2), default=2,
                   help="number of kernels replaying the immutable export concurrently")
    p.add_argument("--report", type=Path, default=FORMAL / "verification")
    p.add_argument("--modules", nargs="+", help="run a partial audit into a separate report directory")
    a = p.parse_args()
    if a.modules and a.report.resolve() == FORMAL / "verification":
        p.error("select a separate --report for a partial run")
    verify(
        a.predecessor,
        a.modules or sorted({p.stem for p in FORMAL.glob("*.lean")} | set(TIER) | CAPSTONES.keys()),
        a.report,
        a.workers,
        a.checker_workers,
    )
