# Lean proofs of the finite-width separation

The three paper theorems were verified from proof-source commit `8774aedb490d70197c54f84058ae6f4cc7a4d7a1` with Lean 4.35.0. Both the standard and paranoid kernels accepted the same 775,217,211-byte proof export. The audit covers every local Lean source and its pinned predecessor imports. [Full receipt](verification-1b/receipt.json) · [Declaration and axiom inventory](verification-1b/declarations.tsv) · [Standard kernel](verification-1b/leanchecker.log) · [Paranoid kernel](verification-1b/leanchecker-paranoid.log)

| Source | Modules | Safe declarations | Theorems |
|---|---:|---:|---:|
| This repository | 217 | 5,495 | 4,275 |
| Pinned predecessor | 48 | 2,181 | 1,865 |
| Total | 265 | 7,676 | 6,140 |

The complete inventory contains zero unsafe declarations. All proofs use only `propext`, `Classical.choice` and `Quot.sound`. The source scan rejects `sorry`, `admit` and `native_decide`. The two kernels took 22 minutes 50 seconds and 32 minutes 6 seconds respectively.

| Complete verification artifact | SHA-256 |
|---|---|
| Receipt JSON | `5d580f512feebc9e69634ce4760a32bda3dd6f26967b43ce9cae6a234e3e5186` |
| Exported proofs | `9c797b620ba8b2c378cd194e5804be19c32a444c8571cb7abedeb0ed022bcf9b` |
| Declaration inventory | `a0ca9716069eeb6c7cfd52bf820e6432e596c669b801d991d1a7e701b379155b` |

`CircleFiniteWidth.HeadlineReLU.coupled_law` collects the two physical endpoint laws, strict positivity, both coefficient limits and the constant target's sliding witness. Its `mixed_endpoint` and `constant_endpoint` specializations expose the finite-network shortfall directly. `separation` proves that the shortfall times physical width tends to positive infinity. `coefficient_limits` and `pure_sliding` expose the normalized limits, certified enclosures and squared-gate identity. Theorem 1 is `CircleFiniteWidth.HeadlineSmooth.smooth_law` together with `frozen_law` and `sharpness`. The latter constructs the nonintegrable signed endpoint. [Moving-gate endpoint laws](HeadlineReLUComplete.lean) · [Coefficients and limits](HeadlineReLU.lean)

## Find a theorem or a proof step

The paper's audit table maps each hypothesis and conclusion to a Lean file, declaration and line. The reader's proof guide follows the dependency chain from complete finite networks to the two scalar limits. For an introduction to the observable and gate motion, start with the first-principles guide. [Statement audit](../paper/statement-audit.md) · [Proof guide](../docs/proof-guide.md) · [From first principles](../docs/from-first-principles.md)

## Reproduce the checks

Run the formal commands below from the repository root. Install Python 3.11 or later, Git, elan and Lean 4.35.0. The predecessor revision is `5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895`. Set `CIRCLE_PREDECESSOR` to the absolute path of its checkout, which contains the predecessor's `formal/` and `layer-rates/` directories. The shared-workspace default is `../white-box-undetectable-structure/release/layer-rate-bias` relative to this repository. Prepare the predecessor's pinned Mathlib dependencies and tools as described in its formal setup guide. Numerical replay commands run separately in `experiments/`. [Pinned formal setup](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/README.md) · [Experiment replay](../experiments/REPRODUCE-next.md)

For an incremental build of the headline statements, or to check a scratch file with the same import path, run

```sh
python3 formal/build.py HeadlineSmooth HeadlineReLUComplete
python3 formal/build.py --check /tmp/scratch.lean
```

The incremental command loads editor objects for prerequisite predecessor modules. New objects and dependency fingerprints live under `formal/.build/lean/`. `--build-dir DIR` selects an isolated directory. The wrapper rebuilds local imports, locks individual module writers, promotes successful compiler outputs and treats compiler warnings as errors when installing a module.

For a clean kernel replay, run the following command. `--workers` controls concurrent frontend compilations. Both kernel checkers read the same immutable exported proof stream concurrently. Set `--checker-workers 1` to replay them sequentially with lower peak memory use.

```sh
python3 formal/verify.py --workers 4 --report /tmp/circle-separation-replay
```

The verifier compiles the local modules and every transitively imported predecessor source in a fresh directory. It checks the predecessor sources against the pinned Git objects and checks the exact Git revisions and tracked sources of the Mathlib dependencies. It scans project sources for unchecked proof commands, obtains an inventory from Lean including private declarations, and exports the dependency closure of every safe declaration. Every exported theorem must carry its proof body. The export's axioms are restricted to `propext`, `Quot.sound` and `Classical.choice`. Both `leanchecker` and `leanchecker-paranoid` independently replay the closed export. The JSON receipt records module names, source digests, dependency revisions, safe-root count and the proof-stream digest. The accompanying TSV enumerates the axiom dependencies of each declaration.

To repeat a smaller verification during development, specify the module names and a separate receipt directory.

```sh
python3 formal/verify.py --modules CounterRadial --report /tmp/radial-replay
```

For the intermediate odd grids, the executable interval test encloses the folded polar kernel, both spectral rates, both face orientations and the full signed contribution allowed on weak faces. It checks the strict lower margin (0.11684) for every odd size from 7 through 99. The block modules use `decide +kernel`. The generator emits their Lean statements, and this command checks that every emitted file matches the release.

```sh
python3 formal/finite_certificate_sources.py --check
```


## Earlier replay of the smooth and frozen laws

Both kernels verified `HeadlineSmooth` and `StrataEndpointAudit` from a clean checkout of `f258adf`. Their combined dependency closure contains 3,845 safe declarations across 99 modules, including 3,115 theorems. The checker accepted the three standard axioms listed above. The proof export has SHA-256 `40353343abc2431984b4e9e97f16a0a468cfd8374e9506f2ab954a5509306556` and the receipt has SHA-256 `a16f5d5363bca3911cbe9513e7898f1f9a29087897bf63040cf1e175a19b81b1`. [Gate receipt](verification-1a/receipt.json) · [Declaration inventory](verification-1a/declarations.tsv)

`CircleFiniteWidth.HeadlineSmooth.smooth_law` bounds the mirrored shortfall for bounded-derivative C³ activations with a positive population Gram through an exponential time window and at the endpoint conditional on a common high-probability event where both copies interpolate. `frozen_law` also covers the unconditional frozen endpoint. `sharpness` proves failure of endpoint integrability for an explicit bounded smooth activation. `CircleStrataEndpoint.live_clarke_endpoint` and `frozen_clarke_endpoint` bound path length and the terminal readout for every global Clarke flow at fixed grid size. [Signed bias and sharpness](HeadlineSmooth.lean) · [Pathwise bounds](StrataEndpoint.lean) · [Borel endpoint maps](StrataEndpointAudit.lean)

```sh
python3 formal/verify.py --modules HeadlineSmooth StrataEndpointAudit --workers 7 --report /tmp/circle-gate-1a
```

## Earlier replay of the scalar coefficient development

Both Lean kernels accepted the proof export from a clean checkout of `f7af390`. The rebuild covered all 66 local modules and 44 modules from the pinned predecessor. Their inventory contains 4,044 safe declarations, including 3,203 theorems. The local modules contribute 1,994 declarations and 1,461 theorems. The export uses only `propext`, `Quot.sound` and `Classical.choice`. [Verification receipt](verification/receipt.json) · [Declaration inventory](verification/declarations.tsv)

The closed export contains 570,418,032 bytes and has SHA-256 `b4e1a041bf9fe1de1e2f3bb1e53eb92ad30319feca8bd60377d000f191c2344c`. With seven frontend workers and the two checker processes running concurrently, the full verification took 46 minutes 10 seconds. The standard checker took 23 minutes 2 seconds and the paranoid checker took 34 minutes 9 seconds. [Standard kernel log](verification/leanchecker.log) · [Paranoid kernel log](verification/leanchecker-paranoid.log)
