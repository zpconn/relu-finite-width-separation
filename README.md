# Moving ReLU Gates Break the O(1/m) Finite-Width Bias Law

Two copies of a network start from the same weights and train on the same labeled points on a circle. Changing the hidden-layer learning rate changes their predictions between training points. How accurately does the infinite-width kernel predict the difference? With mirrored Gaussian initialization and globally frozen ReLU gates, the signed endpoint bias is at most of order $1/m$ in the physical width $m$. Allowing the gates to move produces a strictly positive leading term of order $1/\sqrt m$. The result holds on every fixed odd grid of at least three points, for both a constant target and a constant plus its first cosine harmonic.

[Paper (PDF)](paper/paper.pdf) · [Read on GitHub](paper/paper-reader.md) · [Offline HTML](paper/paper.html) · [First-principles derivation](docs/from-first-principles.md) · [Proof guide](docs/proof-guide.md)

## The observable

Place $N$ equally spaced training points on the unit circle. Each of the $m/2$ independent Gaussian draws $(a,w)$ contributes two neurons with initial parameters $(a,w)$ and $(-a,w)$. Their outputs cancel at initialization. The two training copies share these draws and train both layers. The readout rate is one and the hidden rates are $1/2$ and $2$. Let $Y_{\tau,m}(t)$ be the prediction averaged around the entire circle in the copy with hidden rate $\tau$. For labels of grid mean one define

$$
s_m(t)=N^2\,\mathbb E\!\left[Y_{1/2,m}(t)-Y_{2,m}(t)\right],
\qquad S_m(t)=c_N(t)-s_m(t),
$$

where $c_N(t)$ is the same contrast for the population tangent kernel. A positive shortfall means that the kernel overpredicts the difference between the two trained means. The definition takes the expectation before measuring the size of the error. [Model and theorem statements](paper/manuscript.md) · [Predecessor circle experiment](https://github.com/zpconn/layer-rate-bias/tree/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895)

## What the three theorems establish

1. **Smooth activations and globally frozen ReLU gates.** For a $C^3$ activation with bounded first three derivatives and a positive definite population Gram at both rates, $|S_m(t)|\le C/m$ through an exponential time window. The smooth endpoint estimate conditions on one common high-probability event where both copies interpolate. Globally frozen ReLU also satisfies the endpoint bound under the full Gaussian law. An explicit bounded smooth activation demonstrates why the distinction at infinite time matters. [Smooth and frozen laws](formal/HeadlineSmooth.lean#L183) · [Endpoint counterexample](formal/HeadlineSmooth.lean#L217)
2. **Moving ReLU gates.** For $y=1+\cos u$ and $y\equiv1$, $\sqrt m\,S_m(\infty)$ tends to a strictly positive, target-specific coefficient on every fixed odd $N\ge3$. This includes every measurable selection of global Clarke flows. It takes each finite network to its endpoint before sending width to infinity. [Coupled theorem](formal/HeadlineReLUComplete.lean#L19) · [Statement audit](paper/statement-audit.md)
3. **Two grid limits.** As the odd grid grows, $\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)/N$ tends to a number in $(0.53930430860,0.53930430862)$. The constant-target coefficient itself tends to $21\pi^3/800\in(0.81391476285786,0.81391476285788)$ and its ratio to $N$ tends to zero. In this second case the linear gate defect vanishes and the squared gate records sliding along a training face. [Coefficient limits](formal/HeadlineReLU.lean#L175) · [Sliding identities](formal/HeadlineReLU.lean#L165)

## Numerical evidence

At three training points the mixed-target face calculation gives 1.304715. The direct, time-step-corrected measurement at $2^{31}$ physical neurons was 1.304161. The registered three-width extrapolation gave 1.304832. Its sensitivity interval [1.304348, 1.305319] contains the prediction and fits within the prespecified ±0.05% band. Ordinary Gaussian initialization is a separate empirical comparison. The signed Softplus-2 measurements show suppression over the tested widths and leave its asymptotic exponent unresolved. [Empirical study](paper/empirical-study.md) · [Calibration estimates](experiments/results-next/n3-2b-calibration.csv) · [Reproduce the experiments](experiments/README.md)

![Three direct finite-width measurements and the extrapolated three-node mixed-target coefficient](paper/figures/calibration.png)

## Verification and citation

The standard and paranoid Lean 4.35.0 kernels accepted the same proof export. It contains 7,676 safe declarations, including 6,140 theorems, across 217 project modules and 48 modules from the pinned predecessor. The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`. The numerical archive has independent solver tests and a byte-for-byte replay of seven predecessor tables. [Kernel receipt and hashes](formal/README.md) · [Reproduction guides](experiments/README.md) · [Paper sources and build instructions](paper/README.md)

Zach Conn (2026). *Moving ReLU Gates Break the O(1/m) Finite-Width Bias Law: A Machine-Checked Separation*. [Citation metadata](CITATION.cff) · [Bibliography](paper/references.bib)

The [companion archive](https://github.com/zpconn/circle-finite-width-separation/tree/archive/companion-extensions) preserves the 155-page research dossier, including its growing-grid and Gaussian-transfer analyses.

The proof and manuscript builds reuse material from the pinned layer-rate-bias release. Its [license notice](LICENSE.predecessor) accompanies the repository.
