# AI Usage Disclosure

This repository and its accompanying manuscript were produced with extensive use of generative AI systems. This file records how AI tools were used so that provenance can be disclosed accurately under journal, conference, and preprint-server policies.

## Roles

- **Investigator: Zach Conn.** Directed the research program, formulated the paired hidden-layer learning-rate separation problem, designed and oversaw the empirical calibration cohorts up to $`m = 2^{31}`$ neurons, and is the responsible human author and maintainer for this repository and manuscript.
- **AI systems.** Assisted with mathematical proof engineering, Lean 4 formalization, standalone comparator packaging, numerical verification scripts, and natural-language manuscript editing under the investigator's direction. AI systems are not listed as authors.

## What AI Did

1. **Lean 4 formalization and proof engineering (`formal/`, 217 local modules).**
   Under the investigator's direction, AI research and coding assistants helped develop, refactor, and formalize the 217 local Lean 4 modules in `formal/` building on the pinned public predecessor [`layer-rate-bias`](https://github.com/zpconn/layer-rate-bias) (`5f4f35d`, 48 modules), covering:
   - the mirrored first-variation cancellation, bounded-neuron coercivity bootstrap, static Taylor error bounds, and finite-time / conditional endpoint $`O(1/m)`$ laws for $`C^3`$ activations and globally frozen ReLU (`HeadlineSmooth.lean`, `SmoothBiasTheorem.lean`, `MirrorParity.lean`);
   - the global stratum-length and polynomial all-seed endpoint bounds ($`CB^{18}`$ in weighted parameter length and $`CB^{37}`$ in terminal circle readout) yielding the unconditional frozen-ReLU endpoint law and all-seed live-ReLU integrability (`StrataEndpoint.lean`, `FrozenEndpointMoment.lean`);
   - the bounded $`C^\infty`$ counterexample on $`N = 3`$ proving sharpness of infinite-time conditioning (`ActivationBands.lean`, `SmoothCounterexampleLink.lean`);
   - the moving-ReLU $`\Theta(m^{-1/2})`$ endpoint theorem across all measurable global Clarke selections, including the Erlang small-ball anticoncentration and physical root separation for the slow three-node resonance (`HeadlineReLUComplete.lean`, `ReLUClarkeExperiment.lean`, `ReLUResonanceProbability.lean`, `ReLUThreeFluctuation.lean`);
   - the large-grid limits ($`L_{\mathrm{mix}} \in (0.53930430860, 0.53930430862)`$ and $`21\pi^3/800 \in (0.81391476285786, 0.81391476285788)`$) and constant-target pure Filippov sliding identities $`D_1(t) = 0`$, $`D_2(t) < 0`$ (`HeadlineReLU.lean`, `KappaPositive.lean`, `KappaConstLimit.lean`, `MixedTransport.lean`).

2. **Comparator specification, publishing metadata, and manuscript polish (29 November 2026).**
   Authored by **Antigravity** (Google DeepMind agentic coding assistant) at the investigator's request while keeping all 217 existing verified modules in `formal/` and `formal/verification-1b/` strictly byte-identical. This included:
   - writing the Mathlib-only formal specification [`Challenge/Basic.lean`](Challenge/Basic.lean), zero-sorry [`Solution/Basic.lean`](Solution/Basic.lean), [`Comparator/comparator.json`](Comparator/comparator.json), [`VerifyAxioms.lean`](VerifyAxioms.lean), and [`scripts/verify_challenge.py`](scripts/verify_challenge.py);
   - expanding the machine-learning-theory significance discussion in [`paper/manuscript.md`](paper/manuscript.md) and upgrading all Lean links across the manuscript and Appendix B to exact source line ranges;
   - polishing the AMS-LaTeX template, adding [`formalization.yaml`](formalization.yaml), [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), [`paper/Makefile`](paper/Makefile), GitHub-safe [`README.md`](README.md), CI workflow [`.github/workflows/verify.yml`](.github/workflows/verify.yml), and this disclosure.

## Verification Status

- **Formal proofs (`formal/` + `Solution/Basic.lean`):** 100% machine-checked with Lean 4.35.0 (`leanprover/lean4:v4.35.0`, Mathlib `56a00585`) with zero `sorry` and strictly Lean's three standard axioms (`[propext, Classical.choice, Quot.sound]`). All 265 modules (7,676 safe declarations, 6,140 theorems) are independently replayed by both `leanchecker` and `leanchecker-paranoid` (`formal/verification-1b/receipt.json`), and all three headline theorems in `Challenge/Basic.lean` compile with Mathlib alone and match `Solution/Basic.lean` with exact Lean kernel `Expr` equality (`scripts/verify_challenge.py`).
- **Empirical calibration and figures:** Reproducible from archived CSV tables and verified solver tests (`experiments/README.md`, `paper/figures.py --check`, `paper/proof_attachment.py --verify paper/proof-sources.zip`).
- **Prose, bibliography, and interpretive commentary:** Cross-checked against the Lean declarations, published references (`paper/references-check.md`), and archived numerical tables, but not yet independently reviewed by a human mathematician.
