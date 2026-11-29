# From mirrored to ordinary Gaussian initialization

At width $m=524{,}288$, ordinary Gaussian ReLU networks crossed **21% to 106% more training gates** than their matched mirrored counterparts across five grids and two hidden-layer rates. Randomizing the initial grid output increases the set of neurons that reach a face, and the increase persists in the signed boundary contribution to the population readout. The corresponding Gaussian Softplus-2 experiment instead resolves a shrinking upper envelope for the signed shortfall.

## Smooth suppression and the inverse-width benchmark

Write $H_m=\sqrt m\,S_m$ and let $U=D-D_{\rm static}$. The sign-paired experiment initializes the same hidden weights twice with every readout sign reversed. The paired dynamic score averages $V_+=X_+U_+/d$ and $V_-=X_-U_-/d$, where $d=\mathbb E X^2$. Its population envelope $\sqrt m\,(|S_{\rm static}|+\mathbb E|(V_++V_-)/2|)$ bounds $|H_m|$. A pure leading law $S_m=A/m$ with $A\ne0$ gives $H_{524288}/H_{512}=1/32=3.125\%$. An $O(1/m)$ upper bound alone specifies neither that ratio nor the finite-width ratio of the envelope.

| $N$ | Sign-paired envelope ratio, widest/smallest [95%] | Signed widest $H_m$ [95%], units of $10^{-4}$ |
|---:|---:|---:|
| 3 | 3.25% [2.66%, 4.00%] | 0.072 [−0.948, 1.143] |
| 5 | 4.00% [3.09%, 5.18%] | 0.162 [−0.491, 0.844] |
| 7 | 5.19% [3.95%, 6.78%] | −0.367 [−0.753, 0.003] |

All three signed widest-width intervals contain zero. The positive envelope contracted by a factor of 19–31. Its ratio intervals cover 3.125% on grids 3 and 5, while the grid-7 ratio is measurably higher over this width range. The distinction matters when cancellation makes the signed ratio unstable. [Matched sign experiment](gaussian_transfer.md) · [Benchmark and interval checks](../results-next/gaussian-bridge-softplus.csv)

## ReLU residual modes and first contacts

Use the residual convention $r_0=y-F$. Mirroring gives $F=0$. Ordinary Gaussian initialization gives $F\sim\mathcal N(0,C)$ in the width limit. The signed slope coefficient is $\kappa=\mathbb E[X D_\partial(y-F)]/\mathbb E X^2$, where $X=1-Q_N F$ and $D_\partial$ is the fast-minus-slow projected face contribution. Decompose $F$ into its constant Fourier mode $F_c$ and nonconstant modes $F_a$. They are independent because $C$ is circulant. Applying the same formula to the same Gaussian draws with specified modes set to zero gives the following coefficients. “First harmonic” retains its sine and cosine coordinates. [Fixed-grid reduction](gaussian-limit.md) · [Paired mode calculations](../results-next/gaussian-bridge-summary.csv)

| $N$ | Mirrored | Constant mode only | Nonconstant modes only | Constant and first harmonic | Full Gaussian | Measured Gaussian-minus-mirrored shift at $m=524288$, in coefficient units [95%] |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1.3047 | 1.4444 | 1.4736 | 1.6114 | 1.6114 | 0.379 [0.234, 0.522] |
| 5 | 2.4145 | 2.5215 | 3.4706 | 2.8590 | 3.5349 | 1.336 [0.939, 1.734] |
| 7 | 3.6065 | 3.6298 | 5.4407 | 4.1365 | 5.4988 | 1.915 [1.309, 2.527] |
| 9 | 4.6911 | 4.7455 | 7.3212 | 5.3916 | 7.3743 | 2.433 [1.600, 3.201] |
| 11 | 5.8189 | 5.8380 | 9.2015 | 6.6391 | 9.2484 | 2.874 [1.793, 3.960] |

The full coefficient exceeds the mirrored coefficient by 23.5%, 46.4%, 52.5%, 57.2% and 58.9%. To allocate the interaction between $F_c$ and $F_a$, average the increment from adding a component first and adding it last. This assigns **54.8%, 92.4%, 97.8%, 98.0% and 99.0%** of the respective lifts to nonconstant modes. At $N=11$, adding the harmonics above the first to the constant-plus-first model raises the coefficient from 6.6391 to 9.2484. The regression weight also changes the coefficients. On the full residual distribution, $\kappa-\mathbb E D_\partial$ is 0.0418, 0.0241, 0.0209, 0.0183 and 0.0167. These comparisons isolate two effects that enter when an initially zero output is replaced by a random one. [Finite-width shifts](../results/initialization-comparison.csv) · [Mode and weight estimates](../results-next/gaussian-bridge-summary.csv)

One can also count neurons reaching a training face before evaluating their readout. At a fixed node and orientation, let the rescaled left and right velocities be $u(t)$ and $v(t)=u(t)+r_i(t)/N$, with $r(t)=e^{-K_\tau t/N}(y-F)$. Before its first contact, an offset travels along a single time primitive $U(t)=\int_0^t u$ or $V(t)=\int_0^t v$. Negative-side offsets arriving at zero occupy an interval of length $\max_t(\pm U(t))$, and the positive-side length is $-\min_t(\pm V(t))$. Summing both readout signs gives $\operatorname{range}(U)+\operatorname{range}(V)$, even if a trajectory later slides or returns. The coefficient for the number of distinct neuron/node first contacts divided by $\sqrt m$ is the sum of these ranges over nodes and orientations, times $\tau/(4\pi)$. The factor includes the normal-coordinate density at zero, the mean absolute readout, and the orientation and sign probabilities. For a constant residual $r_0=\mathbf1$ the expression simplifies to $\tau/(2\pi\lambda_0)$.

| $N$ | Modeled contact ratio, $\tau=0.5$ | Trained ratio, $\tau=0.5$ | Modeled contact ratio, $\tau=2$ | Trained ratio, $\tau=2$ |
|---:|---:|---:|---:|---:|
| 3 | 1.215 | 1.207 | 1.173 | 1.215 |
| 5 | 1.449 | 1.454 | 1.302 | 1.321 |
| 7 | 1.811 | 1.795 | 1.517 | 1.498 |
| 9 | 1.913 | 1.956 | 1.534 | 1.551 |
| 11 | 2.017 | 2.057 | 1.595 | 1.619 |

The trained ratio compares mean distinct gates that flipped during accepted Heun updates, using 24 matched Gaussian and mirrored seed families at $m=524288$ and step 0.25. All ten paired difference intervals exclude zero. Conditional first-contact predictions using each individual Gaussian network's initial grid residual correlate 0.946–0.997 with its measured count. Reducing the step to 0.0625 on four matched families changes a mean count divided by $\sqrt m$ by at most 0.037 across both initialization laws. First-contact mass and signed readout displacement measure different features of the same trajectories. [Measured gate counts](../results-next/gaussian-bridge-contact-summary.csv) · [Network protocol](../gaussian_bridge_training.py)

The ablations use eight independent scrambled Sobol nets, each with 4,096 Gaussian draws and their sign reversals. The full-mode coefficients reproduce their archived per-scramble values. Across the five ablations and grids, the largest change in a coefficient mean from 1,024 to 4,096 points per net is 0.0043. Halving the time spacing on a matched subset changes the mean by at most 0.000027. The constant-only counterfactual can preserve an exact three-node tie. Switching its continuation from immediate release to permanent pinning changes an estimated coefficient by at most 0.000013. Independent dense matrix evolution and extrema searches reproduce the first-contact integrals on ten grid/rate tests to $2.3\times10^{-14}$. [Ablation data](../results-next/gaussian-bridge.csv) · [Refinement](../results-next/gaussian-bridge-refined.csv) · [Independent checks](../gaussian_bridge_check.py)
