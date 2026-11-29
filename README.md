# Moving ReLU Gates Break the $`O(1/m)`$ Finite-Width Bias Law: A Machine-Checked Separation

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-informational.svg)](formal/lean-toolchain)
[![Sorry Count: 0](https://img.shields.io/badge/sorry-0%20in%20proofs-brightgreen.svg)](VerifyAxioms.lean)
[![Double-Kernel Replay](https://img.shields.io/badge/leanchecker%20%2B%20paranoid-7%2C676%20safe%20decls-brightgreen.svg)](formal/verification-1b/receipt.json)

**Author:** Zach Conn  
**Manuscript:** [PDF with embedded proof archive](paper/paper.pdf) · [Read on GitHub](paper/paper-reader.md) · [Offline HTML](paper/paper.html) · [arXiv source archive](paper/paper-sources.zip) · [First-principles derivation](docs/from-first-principles.md) · [Proof guide](docs/proof-guide.md)

Two copies of a two-layer neural network start from identical mirrored Gaussian weights, train on the same equally spaced labeled points on the unit circle, and differ only in the hidden-layer learning rate ($`\tau = 1/2`$ vs. $`\tau = 2`$). How accurately does the infinite-width Neural Tangent Kernel (NTK) predict the difference between their circle-averaged predictions at finite physical width $`m = 2L`$?

- For every $`C^3`$ activation with bounded first three derivatives and positive-definite population Gram, the signed bias is $`O(1/m)`$ through exponentially long training horizons and on a common high-probability interpolating endpoint event (with a bounded $`C^\infty`$ counterexample proving infinite-time conditioning is necessary).
- Globally freezing the ReLU gates preserves both-layer training and the exact same initial tangent kernel almost surely, yet still obeys the **unconditional** $`O(1/m)`$ endpoint law.
- Allowing ReLU gates to move breaks the $`O(1/m)`$ law unconditionally to $`\Theta(m^{-1/2})`$ on every odd grid $`N \ge 3`$, across **every** measurable selection of global Clarke flows, with strictly positive target-dependent coefficients scaling as $`\Theta(N/\sqrt{m})`$ on $`y_i = 1 + \cos(2\pi i/N)`$ versus $`\Theta(1/\sqrt{m})`$ with pure Filippov sliding ($`D_1(t) = 0`$, $`D_2(t) < 0`$ a.e.) on $`y_i = 1`$.

---

## Why This Matters in Machine Learning Theory

Infinite-width NTK theory and finite-width perturbative frameworks (the neural tangent hierarchy, Feynman-diagrammatic $`1/m`$ expansions, and effective field theories of deep learning) model finite-width corrections as analytic series in $`1/m`$ around lazy training. Under antisymmetrical (mirrored) initialization, the random initial output vanishes identically and first-order smooth kernel drift cancels, yielding an $`O(1/m)`$ law for smooth networks. This project proves—mechanically in Lean 4—four structural facts for standard ReLU networks:

1. **Smooth $`1/m`$ asymptotics fail at leading order for ReLU.** Even under mirrored initialization and standard NTK parameterization, live ReLU satisfies $`m S_m(\infty) \to +\infty`$ on every odd grid $`N \ge 3`$.
2. **Causal isolation of activation boundaries and Filippov sliding.** Globally frozen ReLU updates both layers from identical initial weights and tangent kernels yet obeys $`|S_m(\infty)| \le C/m`$. Thus the $`\Theta(m^{-1/2})`$ bias is caused specifically by gate crossings and sliding on activation hyperplanes; on the constant target, fractional Clarke/Filippov sliding gates ($`g^2 < g`$ on $`(0,1)`$) drive the entire leading macroscopic bias while the linear gate defect $`D_1`$ vanishes identically.
3. **Target-dependent scaling breaks kernel-only invariance.** Both $`y_i = 1`$ and $`y_i = 1 + \cos(2\pi i/N)`$ share the exact same population NTK benchmark $`c_N(\infty)`$ on every grid, yet moving ReLU gates separate them at leading order: $`\Theta(N/\sqrt{m})`$ versus $`\Theta(1/\sqrt{m})`$.
4. **Sharpness of infinite-time conditioning vs. ReLU homogeneity.** Smooth activations with uniformly bounded derivatives of all orders can still exhibit nonintegrable infinite-time contrasts due to rare convergent interpolating draws, whereas ReLU's homogeneity supplies universal polynomial all-seed length bounds ($`CB^{18}`$ in weighted parameter length and $`CB^{37}`$ in terminal circle readout).

---

## The Paired Learning-Rate Observable

Place $`N \ge 3`$ odd equally spaced training points $`x_j = (\cos u_j, \sin u_j)`$, $`u_j = 2\pi j / N`$, on the unit circle, with labels $`y`$ of grid mean $`Q_N y = 1`$. Draw $`L`$ independent triples $`(a_k, w_k) \sim \mathcal{N}(0, I_3)`$ and pair each with $`(-a_k, w_k)`$ for total physical width $`m = 2L`$ and zero initial output $`f_0 \equiv 0`$. Train two copies from the same draw with readout learning rate $`1`$ and hidden learning rates $`\tau \in \{1/2, 2\}`$, and let $`Y_{\tau, m}(t) = \frac{1}{2\pi}\int_0^{2\pi} f_{\theta_\tau(t)}(\cos u, \sin u)\,du`$. The signed paired slope and shortfall relative to the population NTK benchmark $`c_N(t)`$ are:

```math
s_m(t) = N^2\,\mathbb{E}\bigl[Y_{1/2, m}(t) - Y_{2, m}(t)\bigr],
\qquad
S_m(t) = c_N(t) - s_m(t).
```

---

## Main Theorems and Paper-to-Lean Correspondence

All three headline theorems are stated directly over **Mathlib primitives alone** (zero project-local definitions or predecessor imports) in [`Challenge/Basic.lean`](Challenge/Basic.lean) and proved with zero `sorry` in [`Solution/Basic.lean`](Solution/Basic.lean) from the 217-module kernel-verified library in [`formal/`](formal/).

| Manuscript Result | Core Mathematical Statement | Mathlib-Only Comparator | Formal Library Declarations |
|---|---|---|---|
| **Theorem 1** (Smooth & frozen $`O(1/m)`$ laws + $`C^\infty`$ sharpness) | $`\sup_{0 \le t \le e^{cm}} |S_m(t)| \le C/m`$ and $`|c_N(\infty) - s_{m \mid G_m}(\infty)| \le C/m`$ for bounded-$`C^3`$ smooth activations; unconditional $`|S_m(\infty)| \le C/m`$ for globally frozen ReLU; bounded-$`C^\infty`$ counterexample on $`N = 3`$ with nonintegrable endpoint contrast for all $`m = 6b \ge 48`$ | [`Challenge/Basic.lean#L63-L211`](Challenge/Basic.lean#L63-L211) · [`Solution/Basic.lean#L160-L482`](Solution/Basic.lean#L160-L482) | [`HeadlineSmooth.lean#L183-L244`](formal/HeadlineSmooth.lean#L183-L244) · [`StrataEndpoint.lean#L485-L511`](formal/StrataEndpoint.lean#L485-L511) · [`SmoothBiasTheorem.lean#L38-L175`](formal/SmoothBiasTheorem.lean#L38-L175) |
| **Theorem 2** (Moving-ReLU $`\Theta(m^{-1/2})`$ endpoint separation) | On every odd $`N \ge 3`$, measurable global Clarke selections exist with all-seed endpoint convergence and integrable contrast, and $`\sqrt{2L}\,S_{2L}(\infty) \to \kappa_{\mathrm{mir}}^{h}(N) > 0`$ (hence $`(2L)\,S_{2L}(\infty) \to +\infty`$) for both $`y_j = 1 + \cos u_j`$ and $`y_j = 1`$ across every measurable selection | [`Challenge/Basic.lean#L233-L311`](Challenge/Basic.lean#L233-L311) · [`Solution/Basic.lean#L485-L613`](Solution/Basic.lean#L485-L613) | [`HeadlineReLUComplete.lean#L19-L64`](formal/HeadlineReLUComplete.lean#L19-L64) · [`ReLUClarkeExperiment.lean#L20-L65`](formal/ReLUClarkeExperiment.lean#L20-L65) |
| **Theorem 3** (Large-grid limits & pure sliding) | Along odd $`N \to \infty`$, $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)/N \to L_{\mathrm{mix}} = \frac{128}{96 + 9\pi^2} - \frac{32}{120 + 9\pi^2} \in (0.53930430860, 0.53930430862)`$, while $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N) \to \frac{21\pi^3}{800} \in (0.81391476285786, 0.81391476285788)`$ and $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)/N \to 0`$; on $`y_j = 1`$, $`D_1(t) = 0`$ and $`D_2(t) = -\frac{1 - e^{-\lambda t}}{4 N \lambda} < 0`$ a.e. | [`Challenge/Basic.lean#L328-L420`](Challenge/Basic.lean#L328-L420) · [`Solution/Basic.lean#L616-L832`](Solution/Basic.lean#L616-L832) | [`HeadlineReLU.lean#L165-L202`](formal/HeadlineReLU.lean#L165-L202) · [`KappaPositive.lean#L83-L117`](formal/KappaPositive.lean#L83-L117) · [`KappaConstLimit.lean#L284-L330`](formal/KappaConstLimit.lean#L284-L330) |

See [Appendix B (Statement Audit)](paper/statement-audit.md) for the complete 108-entry declaration table with exact source line ranges.

---

## Numerical Calibration up to $`2^{31}`$ Neurons

At three training points, the mixed-target face integral evaluates to `1.304715`. On a prespecified 64-family shared-seed cohort up to width $`m = 2^{31} = 2{,}147{,}483{,}648`$ neurons, the direct time-step-corrected measurement at $`2^{31}`$ neurons is `1.304161 [1.304086, 1.304237]`, and the registered three-width extrapolation yields **`1.304832 [1.304439, 1.305226]`** (expanded sensitivity interval `[1.304348, 1.305319]`, inside the prespecified ±0.05% band `[1.304063, 1.305367]`). Additional experiments compare Softplus, GELU, squared ReLU, LeakyReLU, and ordinary independent Gaussian initialization. See [Empirical Study](paper/empirical-study.md), [Calibration Estimates](experiments/results-next/n3-2b-calibration.csv), and [Experiment Reproduction Guide](experiments/README.md).

![Three direct finite-width measurements and the extrapolated three-node mixed-target coefficient](paper/figures/calibration.png)

---

## Verification

### 1. Mathlib-Only Comparator and Axiom Audit

Verify that `Challenge/Basic.lean` compiles using **only Mathlib**, `Solution/Basic.lean` compiles with `-DwarningAsError=true` and zero `sorry`, all three theorem types have exact Lean kernel `Expr` equality against [`Comparator/comparator.json`](Comparator/comparator.json), and all 46 audited declarations in [`VerifyAxioms.lean`](VerifyAxioms.lean) depend strictly on `[propext, Classical.choice, Quot.sound]`:

```sh
python3 scripts/verify_challenge.py
```

(Pass `--predecessor /path/to/layer-rate-bias` if the pinned public predecessor checkout at commit `5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895` is not in the default sibling directory.)

### 2. Full Double-Kernel Replay (`leanchecker` + `leanchecker-paranoid`)

All 217 local Lean 4 modules in `formal/` and 48 pinned predecessor modules (265 modules, 7,676 safe declarations, 6,140 theorems, Lean `v4.35.0`, Mathlib `56a00585`) are cryptographically attested in [`formal/verification-1b/receipt.json`](formal/verification-1b/receipt.json) and independently replayable:

```sh
git clone https://github.com/zpconn/layer-rate-bias.git replay-predecessor
git -C replay-predecessor checkout --detach 5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895
(cd replay-predecessor/formal && lake exe cache get)
python3 formal/verify.py --predecessor replay-predecessor --report replay-results
```

### 3. Manuscript, Embedded Proof Supplement, and arXiv Source Verification

```sh
python3 paper/build.py --check
python3 paper/proof_attachment.py --verify paper/proof-sources.zip
python3 paper/check_arxiv.py paper/paper-sources.zip --reference paper/paper.pdf
```

See [`paper/Makefile`](paper/Makefile) and [`paper/README.md`](paper/README.md) for rebuilding all paper editions (`paper.pdf`, `paper.html`, `paper-reader.md`, `paper-sources.zip`, `proof-sources.zip`).

---

## Repository Layout

| Path | Contents |
|---|---|
| [`Challenge/Basic.lean`](Challenge/Basic.lean), [`Challenge.lean`](Challenge.lean) | Standalone Mathlib-only specification of Theorems 1–3 (zero project/predecessor imports) |
| [`Solution/Basic.lean`](Solution/Basic.lean), [`Solution.lean`](Solution.lean) | Zero-sorry proofs of the exact Mathlib-only comparator theorems |
| [`Comparator/comparator.json`](Comparator/comparator.json) | Formal comparator manifest (`Challenge.Basic` vs. `Solution.Basic`, standard axioms only) |
| [`VerifyAxioms.lean`](VerifyAxioms.lean), [`scripts/verify_challenge.py`](scripts/verify_challenge.py) | 46-theorem axiom audit and automated Mathlib-only / kernel `Expr` / axiom verifier |
| [`formal/`](formal/) | 217 kernel-verified Lean 4.35.0 modules, `build.py`, `verify.py`, and `verification-1b/` double-kernel receipts |
| [`paper/`](paper/) | Six-chapter manuscript source, AMS-LaTeX templates, `paper.pdf`, `paper.html`, `paper-reader.md`, `paper-sources.zip`, `proof-sources.zip`, `00README.json`, `Makefile` |
| [`experiments/`](experiments/) | C++/Python solvers, archived calibration tables up to $`2^{31}`$ neurons, and verification scripts |
| [`docs/`](docs/) | First-principles derivation and Lean proof guide |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar `v0.4` schema) |
| [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) | Detailed disclosure of AI tool usage and verification boundaries |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), [`LICENSE.predecessor`](LICENSE.predecessor) | Citation metadata and Apache-2.0 licensing / predecessor attribution |

---

## Citation & Licensing

Released under the [Apache License, Version 2.0](LICENSE) (see also [NOTICE](NOTICE) and [LICENSE.predecessor](LICENSE.predecessor)). For citation metadata, see [`CITATION.cff`](CITATION.cff) and [`paper/references.bib`](paper/references.bib).

> Zach Conn (2026). *Moving ReLU Gates Break the $`O(1/m)`$ Finite-Width Bias Law: A Machine-Checked Separation*.

The [companion archive](https://github.com/zpconn/circle-finite-width-separation/tree/archive/companion-extensions) preserves the 155-page research dossier, including its growing-grid and Gaussian-transfer analyses.
