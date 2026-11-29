# Moving ReLU Gates Break the O(1/m) Finite-Width Bias Law

Changing the hidden-layer learning rate changes what a trained network predicts between the training points. On an odd circle grid, a mirrored network with globally frozen ReLU gates has an endpoint bias of order at most $1/m$. Allow the gates to move, and the same experiment has a positive bias of order $1/\sqrt m$. The coefficient depends on the target. The paper proves the separation for the actual coupled gradient flow, including its infinite-time readout.

The paper has 26 pages of main text, a three-page numerical appendix and a five-page statement audit. [Paper (PDF)](paper.pdf) · [Offline HTML edition](paper.html) · [Statement audit](statement-audit.md) · [Lean verification receipt](formal/verification-1b/receipt.json)

## Results

The grid size $N\ge 3$ is odd, the total physical width is $m=2L$, and the $L$ independent Gaussian triples initialize opposite readouts with identical hidden weights. Two copies share the same initialization. Write $Qf$ for the mean prediction around the circle, $s_m=N^2\mathbb E[Qf_{1/2}-Qf_2]$ for the trained slope and $S_m=c_N-s_m$ for its signed shortfall from the population reference. At finite observation times both terms use that time.

| Result | Checked statement |
|---|---|
| Smooth and frozen gates | For $C^3$ activations with bounded first three derivatives and a positive population Gram, $\lvert S_m(t)\rvert\le C/m$ up to an exponential time horizon. At infinite time the smooth result conditions on one common high-probability interpolation event. Globally frozen ReLU gates admit an unconditional endpoint bound. A bounded smooth example has a nonintegrable endpoint contrast. [Smooth and frozen theorems](formal/HeadlineSmooth.lean) |
| Moving ReLU gates | For either target and every measurable choice of global Clarke flows, $\sqrt m\,S_m(\infty)\to\kappa_{\mathrm{mir}}(N)>0$ at fixed $N$. Both endpoint readouts exist at every seed. [Coupled law](formal/HeadlineReLUComplete.lean) · [Physical endpoint bounds](formal/StrataEndpoint.lean) |
| Target dependence | For $y=1+\cos u$, the mixed coefficient divided by $N$ tends along odd grids to a number in $(0.53930430860,0.53930430862)$. For $y\equiv1$, the coefficient itself tends to $21\pi^3/800\in(0.81391476285786,0.81391476285788)$ and its ratio to $N$ tends to zero. The first gate moment vanishes while the squared-gate term survives. [Coefficients and enclosures](formal/HeadlineReLU.lean) |

At $N=3$, the step-corrected direct estimate at $2^{31}$ neurons is 1.304161. The three-width extrapolation is 1.304832 and the one-face calculation predicts 1.304715. The registered sensitivity interval [1.304348, 1.305319] fits inside the ±0.05% calibration band. The empirical chapter also reports ordinary Gaussian ReLU comparisons and the signed Softplus-2 experiment, including uncertainty in the fitted decay. [Calibration data](results-next/n3-2b-calibration.csv) · [Decision calculation](results-next/n3-2b-gate.csv) · [Empirical study](empirical-study.md)

## Verification and reproduction

Both Lean 4.35.0 kernels accepted the same closed proof export built from commit `8774aedb490d70197c54f84058ae6f4cc7a4d7a1`. The inventory covers 7,676 safe declarations, including 6,140 theorems in 217 local modules and 48 predecessor modules. The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`. [Verifier, hashes and logs](formal/README.md) · [Per-declaration inventory](formal/verification-1b/declarations.tsv)

The pinned scientific predecessor is `white-box-undetectable-structure/release/layer-rate-bias/` in the shared workspace, commit `5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895`. The numerical checks cover the baseline archive, the 83-file follow-up archive, independent solver comparisons and a byte-for-byte replay of seven original trajectory and summary tables. [Pinned predecessor](https://github.com/zpconn/layer-rate-bias/tree/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895) · [Reproduce the study](REPRODUCE.md) · [Calibration and follow-up solvers](REPRODUCE-next.md) · [Build the paper](paper/README.md)

The 155-page research dossier, including its growing-grid and i.i.d. Gaussian analyses, is preserved at `6eacd42` on the private archive branch. [Archive branch](https://github.com/zpconn/circle-finite-width-separation/tree/archive/companion-extensions) · [Archived PDF](https://github.com/zpconn/circle-finite-width-separation/blob/6eacd42df4f47dd0de69f1aae1afec5909d80821/paper.pdf)
