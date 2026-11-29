# Signed smooth-activation shortfall under mirrored initialization

Mirrored initialization fixes the deficit $X=1$. The signed shortfall is
$S=c_N-\mathbb E D$, with $D=N^2(Y_{1/2}-Y_2)$. For each of the five
smooth or $C^1$ choices, the static anchor uses 96 seed clusters on all
three grids and six widths. Eight of those same clusters supply the
trained networks. The calculation subtracts the mean measured motion
$D-D_{\rm static}$ from the controlled estimate of $c_N-\mathbb E D_{\rm static}$.
The sign convention permits both positive and negative shifts.

## Calculation

Each independent hidden pair contributes one sample to $K_j$ and $q_j$.
With $L=m/2$, $P=qK^{-1}$, $B_j=(q_j-PK_j)K^{-1}$ and
$U_j=-(K_j-K)K^{-1}y$, subtract the centered linear term $\bar B y$ and
the off-diagonal quadratic term $L^{-2}\sum_{i\ne j}B_i U_j$ from each
empirical copy’s population shift. Independence makes the second
quantity mean zero. The covariance involving $f_0$ vanishes identically
in the mirrored network. The trained-network motion uses the actual
endpoint of each matched finite network. Dense direct Jacobian and
all-pairs quadratic-control checks cover both initialization types.

In each bootstrap replicate the eight matched clusters are resampled
jointly for flow and static results at every width. The 88 static-only
clusters are resampled separately. A signed amplitude and exponent fit
$mS=A(m/m_0)^{1-\alpha}$ by weighted least squares with inverse marginal
bootstrap variances. This avoids inverting a six-width covariance from
only eight flow clusters. Cross-width correlations enter both percentile
intervals and the lack-of-fit test, which recenters each bootstrap vector
at the fitted model and refits. A free exponent uses a fixed grid from
−1 to 3 in steps of 0.0025. Fits reaching the search endpoint indicate
a poorly identified exponent. P-values and intervals below are pointwise.
Eight flow seeds limit the accuracy of tail probabilities.

The magnitude diagnostic uses the triangle inequality
$|S|\le |c_N-\mathbb E D_{\rm static}|+\mathbb E|D-D_{\rm static}|$.
The cell archive gives its plug-in estimate and a pointwise bootstrap
upper confidence limit, combining a 97.5% two-sided interval for the
static term with a 97.5% upper bound for the mean absolute motion.
This inequality bounds the deterministic shortfall and does not bound
the mean absolute error of a randomly drawn trained network.

Run the commands from the `experiments/` directory.

```sh
OPENBLAS_NUM_THREADS=1 python static_activation_check.py
OPENBLAS_NUM_THREADS=1 python static_activation.py --mirrored-smooth --seeds 96 --workers 3
OPENBLAS_NUM_THREADS=1 python static_mirror_summary.py
```

The archive includes unadjusted and adjusted cell means, both components,
intervals, the magnitude envelope and endpoint projection sensitivity.
Fits cover all six widths and the four widest, with free, inverse-width
and inverse-square-root models. [Cell estimates](../results/static-mirror-smooth-cells.csv)
and [fit diagnostics](../results/static-mirror-smooth-fits.csv).

## Four widest widths

Across $m=8192$ through $524288$, the fixed half-power model fails the
pointwise lack-of-fit check in 10 of 15 activation/grid combinations.
The fixed inverse-width model fails in two. Eleven free-fit intervals
exclude 0.5 and include 1 with a free-model lack-of-fit $p$-value above
0.05. GELU at $N=7$ and Softplus with either $\beta=2$ or $5$ at
$N=5$ have broad signed intervals that admit both exponents. At the
widest width the pointwise upper magnitude envelopes span
$3.30\times10^{-9}$ to $1.08\times10^{-5}$.

| Activation | $N$ | Signed $\alpha$ [95% interval] | Free-fit $p$ | Fixed $1/m$ $p$ | Fixed $1/\sqrt m$ $p$ | Envelope $\alpha$ |
|---|---:|---:|---:|---:|---:|---:|
| ReLU² | 3 | 1.03 [0.94, 1.11] | 0.333 | 0.453 | <0.001 | 1.04 |
| ReLU² | 5 | 0.97 [0.94, 1.00] | 0.159 | 0.019 | <0.001 | 0.97 |
| ReLU² | 7 | 1.00 [0.81, 1.14] | 0.884 | 0.977 | <0.001 | 1.03 |
| GELU | 3 | 1.02 [0.91, 1.09] | 0.096 | 0.328 | <0.001 | 1.02 |
| GELU | 5 | 1.34 [0.53, 3.00] | 0.903 | 0.515 | 0.216 | 1.33 |
| GELU | 7 | 3.00 [-0.08, 3.00] | 0.577 | 0.253 | 0.386 | 1.44 |
| Softplus 2 | 3 | 1.25 [0.71, 1.54] | 0.181 | 0.234 | 0.054 | 1.39 |
| Softplus 2 | 5 | 0.81 [-1.00, 1.48] | 0.628 | 0.707 | 0.745 | 1.22 |
| Softplus 2 | 7 | 1.08 [0.68, 1.26] | 0.464 | 0.654 | 0.033 | 1.23 |
| Softplus 5 | 3 | 1.02 [0.81, 1.21] | 0.657 | 0.852 | <0.001 | 1.15 |
| Softplus 5 | 5 | 0.39 [-1.00, 1.38] | 0.489 | 0.500 | 0.715 | 1.44 |
| Softplus 5 | 7 | 1.37 [0.99, 1.58] | 0.512 | 0.029 | 0.003 | 1.31 |
| Softplus 20 | 3 | 1.02 [0.91, 1.12] | 0.664 | 0.832 | <0.001 | 1.03 |
| Softplus 20 | 5 | 1.06 [0.94, 1.17] | 0.661 | 0.346 | <0.001 | 1.07 |
| Softplus 20 | 7 | 1.07 [0.94, 1.19] | 0.474 | 0.396 | <0.001 | 1.08 |

Across all six widths the fixed half-power model fails in 9 of 15
series and the fixed inverse model fails in one. Strongest support for
faster decay on the four widest widths comes from Softplus with
$\beta=20$ and ReLU². Each rejects the half-power model at all three
grids. In ReLU² at $N=5$ the fitted exponent is 0.965 and its upper
interval endpoint is 0.995. Signed and magnitude estimates support
substantial suppression of the smooth shift under mirroring. The
requested classification of every signed smooth series remains open.

## Integrated diagonal sensitivity check

The same-neuron diagonal can be integrated deterministically for each
fixed activation, grid, and rate. At each feature direction and radial
coordinate write the Gram as $U+\tau a^2 V$ and the projected
population row as $b_u+\tau a^2b_v=q_j-PK_j$. The exact mean of the
quadratic term at width $m$ is
$-(2/m)\mathbb E[(b_u+\tau a^2 b_v)K^{-1}(U+\tau a^2V)K^{-1}y]$.
The readout integral uses $\mathbb E a^2=1$ and $\mathbb E a^4=3$.
Polar quadrature splits the angular integral at every grid gate. Three
successive grids increase radial and angular order and expand the
radial cutoff from 12 to 14 and then 16. The last two agree to
$3\times10^{-12}$ in the single-copy $mN^2$-scaled coefficients. These
are Taylor coefficients of the static interpolation map around its
population moments. The expectation of the centered finite-sample
control is unchanged whether the true endpoint follows this Taylor
expansion closely or has a substantial higher-order remainder.

Replacing the empirical diagonal with this deterministic mean removes
the fixed-$1/m$ lack-of-fit flag for ReLU² at $N=5$. Its four-widest
exponent becomes 1.010 [0.995, 1.025]. Across all six widths the fixed
inverse model passes the pointwise lack-of-fit test for all 15 series,
and the half-power model fails for 10. Across the four widest widths
the half-power model still fails for 10 series. GELU at $N=7$ and
Softplus with $\beta=2,5$ at $N=5$ still admit both exponents.
[Integrated coefficients](../results/static-mirror-smooth-prefactors.csv),
[adjusted cell means](../results/static-mirror-smooth-exact-cells.csv)
and [fit checks](../results/static-mirror-smooth-exact-fits.csv).

```sh
OPENBLAS_NUM_THREADS=1 python static_mirror_prefactor.py
OPENBLAS_NUM_THREADS=1 python static_mirror_summary.py \
    --prefactors results/static-mirror-smooth-prefactors.csv \
    --prefix results/static-mirror-smooth-exact
```

At $m=524288$ the corresponding mirrored ReLU controlled shortfalls
are 0.001756, 0.003272 and 0.004813 for $N=3,5,7$. Across the five
smooth activations, the largest pointwise upper envelope at each grid
is 0.00000973, 0.00001076 and 0.00001009. Each smooth upper endpoint
lies below 0.6% of the corresponding ReLU lower endpoint. This
describes the observed magnitudes at one width. [Mirrored ReLU
measurements](../results/1d/antisymmetric_cells.csv)

## Independent replication of four uncertain signed series

The pilot selected GELU at $N=5,7$ and Softplus with $\beta=2,5$ at
$N=5$. Seeds 8–95 provided 88 new paired full-network runs per width
and cell. Each resampled cluster includes all six widths and its matching
integrated-diagonal static score. The four-widest window gives these
pointwise estimates.

| Activation | $N$ | $\alpha$ [95% interval] | Fixed inverse $p$ | Fixed half $p$ | $mS$ at 524288 [95% interval] |
|---|---:|---:|---:|---:|---:|
| Softplus 2 | 5 | 0.833 [0.518, 1.035] | 0.321 | 0.166 | −0.002842 [−0.003291, −0.002396] |
| Softplus 5 | 5 | 0.855 [0.478, 1.088] | 0.330 | 0.174 | −0.033169 [−0.041307, −0.025429] |
| GELU | 5 | 0.363 [−1.000, 1.454] | 0.665 | 0.979 | −0.001967 [−0.003102, −0.000833] |
| GELU | 7 | −0.453 [−1.000, 3.000] | 0.499 | 0.827 | 0.000309 [0.000036, 0.000578] |

The widest signed shifts are resolved separately from estimating a
decay rate across widths. All four inverse fits and all four half-power
fits pass the 0.05 pointwise lack-of-fit check on the four widest
widths. The largest-width motion and static contribution can have
very different signs and precision in this design.
[Held-out estimates](../results/static-mirror-smooth-holdout-cells.csv),
[held-out fits](../results/static-mirror-smooth-holdout-fits.csv) and
[pooled 96-seed fits](../results/static-mirror-smooth-pooled-fits.csv).

```sh
OPENBLAS_NUM_THREADS=1 python static_mirror_holdout.py
```

For seed 8 at the widest width, quartering both integration step
parameters changed the residual-corrected scaled motion $m(D-D_{\rm
static})$ in absolute value by $2.01\times10^{-7}$ (Softplus 2,
$N=5$), $1.39\times10^{-5}$ (Softplus 5, $N=5$),
$4.75\times10^{-7}$ (GELU, $N=5$), and $1.04\times10^{-9}$ (GELU,
$N=7$). Each change is small relative to its held-out interval width
for $mS$. This comparison covers one independent seed per selected
series. [Refined networks](../results/activation-flow-mirrored-refinement.csv)
