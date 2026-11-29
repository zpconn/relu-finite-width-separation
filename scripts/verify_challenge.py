#!/usr/bin/env python3
"""Verify the Mathlib-only Challenge, zero-sorry Solution, exact kernel type match, and axioms."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "formal"))
import build as formal_build  # noqa: E402

FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern|partial)\b"
)


def strip_comments(text: str) -> str:
    return re.sub(r"/\-.*?\-/|--[^\n]*", "", text, flags=re.S)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--predecessor", type=Path, help="Path to pinned layer-rate-bias checkout")
    parser.add_argument("--build-dir", type=Path, help="Path to formal/.build cache")
    args = parser.parse_args()

    comp_path = ROOT / "Comparator/comparator.json"
    comp = json.loads(comp_path.read_text())
    challenge_mod = comp["challenge_module"]
    solution_mod = comp["solution_module"]
    theorems = comp["theorem_names"]
    permitted = set(comp["permitted_axioms"])

    challenge_src = ROOT / (challenge_mod.replace(".", "/") + ".lean")
    solution_src = ROOT / (solution_mod.replace(".", "/") + ".lean")

    # 1. Static checks on Challenge and Solution sources
    challenge_imports = list(formal_build.imports(challenge_src))
    non_mathlib = [imp for imp in challenge_imports if not imp.startswith("Mathlib.")]
    if non_mathlib:
        raise SystemExit(f"Challenge imports non-Mathlib modules: {non_mathlib}")

    sol_clean = strip_comments(solution_src.read_text())
    bad = FORBIDDEN.findall(sol_clean)
    if bad:
        raise SystemExit(f"Forbidden token(s) in {solution_src}: {sorted(set(bad))}")

    cfg = formal_build.configuration(args.predecessor, args.build_dir)
    pkg, _stage, out, bin_dir, full_env = cfg
    finished: dict[str, str] = {}
    for src_file in (solution_src, ROOT / "VerifyAxioms.lean"):
        for dep in formal_build.imports(src_file):
            if (ROOT / "formal" / (dep + ".lean")).is_file():
                formal_build.build_module(dep, cfg, finished)
    packages = json.loads((pkg / "lake-manifest.json").read_text())["packages"]
    mathlib_paths = [
        (pkg / ".lake/packages" / p["name"] / ".lake/build/lib/lean").resolve()
        for p in packages
    ]

    with tempfile.TemporaryDirectory(prefix="circle-comparator-") as tmp_str:
        tmp = Path(tmp_str)
        chal_lib = tmp / "chal"
        sol_lib = tmp / "sol"
        (chal_lib / "Challenge").mkdir(parents=True)
        (sol_lib / "Solution").mkdir(parents=True)

        # 2. Compile Challenge/Basic.lean with ONLY Mathlib on LEAN_PATH
        chal_env = {
            **os.environ,
            "LEAN_PATH": os.pathsep.join([str(chal_lib), *map(str, mathlib_paths)]),
            "PATH": str(bin_dir) + os.pathsep + os.environ["PATH"],
            "ELAN_TOOLCHAIN": formal_build.TOOLCHAIN,
        }
        print("[1/4] Typechecking Challenge/Basic.lean with Mathlib-only LEAN_PATH...")
        subprocess.run(
            [
                bin_dir / "lean",
                "-o",
                chal_lib / "Challenge/Basic.olean",
                str(challenge_src),
            ],
            env=chal_env,
            cwd=ROOT,
            check=True,
        )

        # 3. Compile Solution/Basic.lean with -DwarningAsError=true
        sol_env = {
            **full_env,
            "LEAN_PATH": os.pathsep.join([str(sol_lib), full_env["LEAN_PATH"]]),
        }
        print("[2/4] Typechecking Solution/Basic.lean with -DwarningAsError=true...")
        subprocess.run(
            [
                bin_dir / "lean",
                "-DwarningAsError=true",
                "-o",
                sol_lib / "Solution/Basic.olean",
                str(solution_src),
            ],
            env=sol_env,
            cwd=ROOT,
            check=True,
        )

        # 4. Kernel Expr-equality + axiom check between Challenge.Basic and Solution.Basic
        print("[3/4] Checking exact kernel theorem-type equality and permitted axioms...")
        compare_lean = tmp / "CheckComparator.lean"
        thm_list = ", ".join(f"`{t}" for t in theorems)
        perm_list = ", ".join(f"`{a}" for a in sorted(permitted))
        compare_lean.write_text(
            f"""import Lean
import Lean.Util.CollectAxioms

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let chalEnv ← importModules #[{{ module := `{challenge_mod} }}] {{}}
  let solEnv ← importModules #[{{ module := `{solution_mod} }}] {{}}
  let targets : List Name := [{thm_list}]
  let permitted : List Name := [{perm_list}]
  for name in targets do
    let some cInfo := chalEnv.find? name
      | throw <| IO.userError s!"Missing in {challenge_mod}: {{name}}"
    let some sInfo := solEnv.find? name
      | throw <| IO.userError s!"Missing in {solution_mod}: {{name}}"
    let .thmInfo _ := sInfo
      | throw <| IO.userError s!"Not a theorem in {solution_mod}: {{name}}"
    if cInfo.levelParams != sInfo.levelParams then
      throw <| IO.userError s!"Universe parameter mismatch for {{name}}"
    if cInfo.type != sInfo.type then
      throw <| IO.userError s!"Kernel Expr type mismatch for {{name}}"
    let (axioms, _) ← Core.CoreM.toIO (Lean.collectAxioms name) {{ fileName := "", fileMap := default }} {{ env := solEnv }}
    let bad := axioms.toList.filter fun ax => !permitted.contains ax
    if !bad.isEmpty then
      throw <| IO.userError s!"Disallowed axioms for {{name}}: {{bad}}"
    IO.println s!"OK {{name}} (exact kernel Expr match; axioms: {{axioms.toList}})"
"""
        )
        both_env = {
            **full_env,
            "LEAN_PATH": os.pathsep.join([str(chal_lib), str(sol_lib), full_env["LEAN_PATH"]]),
        }
        subprocess.run(
            [bin_dir / "lean", "--run", str(compare_lean)],
            env=both_env,
            cwd=ROOT,
            check=True,
        )

        # 5. Run VerifyAxioms.lean and validate every #print axioms line
        print("[4/4] Running VerifyAxioms.lean...")
        res = subprocess.run(
            [bin_dir / "lean", str(ROOT / "VerifyAxioms.lean")],
            env=sol_env,
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        entries = []
        for raw_line in res.stdout.splitlines():
            if not raw_line.strip():
                continue
            if raw_line.startswith("'") or not entries:
                entries.append(raw_line.strip())
            else:
                entries[-1] = entries[-1] + " " + raw_line.strip()
        audited = 0
        for line in entries:
            m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
            if not m:
                if "does not depend on any axioms" in line:
                    audited += 1
                    continue
                raise SystemExit(f"Unexpected VerifyAxioms.lean output: {line}")
            name, ax_str = m.group(1), m.group(2)
            used = {a.strip() for a in ax_str.split(",") if a.strip()}
            disallowed = used - permitted
            if disallowed:
                raise SystemExit(f"{name} uses disallowed axioms: {sorted(disallowed)}")
            audited += 1
        expected_lines = sum(
            1
            for line in (ROOT / "VerifyAxioms.lean").read_text().splitlines()
            if line.strip().startswith("#print axioms ")
        )
        if audited != expected_lines:
            raise SystemExit(f"Expected {expected_lines} audited theorems, got {audited}")
        print(
            f"PASS: Challenge/Basic.lean is Mathlib-only, {len(theorems)}/3 comparator "
            f"theorems have exact kernel Expr equality, and {audited}/{audited} theorems "
            f"in VerifyAxioms.lean use strictly {sorted(permitted)}."
        )


if __name__ == "__main__":
    main()
