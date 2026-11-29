# Gaussian-initialization transfer for Softplus with β = 2

This track asks whether the mirrored finite-width suppression transfers to
the original through-origin regression on an i.i.d. Gaussian network. Set
$H_m=\sqrt m\,(c_N-\mathbb E[XD]/\mathbb E[X^2])$. A persistent
$m^{-1/2}$ term would leave a nonzero limiting $H_m$. Cancellation of
that order permits any $H_m\to0$, including logarithmic corrections to
inverse-width decay.

## Static anchor and matched motion

Every width and grid uses 1,024 nested PCG64 seed families for the
empirical static Gram solve. The flow uses 200, 128, and 96 of those
families at $N=3,5,7$. Exact sign conditioning integrates out the
readout signs of the static interpolation problem. The empirical
quadratic control is centered with a deterministic Gaussian moment
integral. For one copy let $B_j=(q_j-PK_j)K^{-1}$ and $C_j=a_j^2hh^T$.
The single-copy coefficient before dividing by $\mathbb E X^2$ is

$$
\mathbb E\left[B_j\{ C_j Q-K_j K^{-1}(y+CQ)\}\right].
$$

The slow and fast coefficients combine with the signed shortfall contrast.
Integration uses the first two even moments of the readout (1 and 3),
Gaussian radial quadrature, and angular quadrature on the circle. Raising
orders and expanding the radial cutoff from 12 to 14 changes the
resulting $mS_{\rm static}$ coefficients by less than $7\times10^{-15}$.
The coefficients are −0.000567144, −0.000460334, and −0.000769027.
The exact static estimate retains the measured higher-order remainder.

For motion $U=D-D_{\rm static}$ the signed contribution to the shortfall is
$-\mathbb E[XU]/d$ with known $d=\mathbb E X^2$. The tables split it
into $-\mathbb E U/d$ and $\mathbb E[(Q_N f_0)U]/d$. The second term
accounts for the correlation of the evolving nonlinear network with its
initial grid output. The initial residual entering the training trajectory
depends on the readout signs. Averaging the static problem over signs
alone therefore gives no such cancellation for the dynamic term.

A global readout reversal reuses the same weights and absolute readouts.
It sends $f_0$ to $-f_0$ and leaves the initial Gram matrices invariant.
For the two resulting trajectories let $U_+,U_-$ be their measured motions
and $v=Q_N f_{0,+}$. Their averaged signed dynamical numerator equals
$-(U_++U_-)/2+v(U_+-U_-)/2$. Correlation between the initial output and
the sign-odd part of the motion survives this variance reduction. The
paired runs sample the same Gaussian population estimand. The seed
bootstrap treats each sign pair as one independent cluster.

## Direct scale and extrapolation tests

Cell tables report $S_m$, $H_m$, each static/dynamic component and paired
95% percentile intervals. Separate contrasts measure changes in $H_m$
over adjacent widths, all six widths, and the four widest. Bootstrap
replicates jointly resample every seed across widths and learning rates.
The fully matched static/flow seeds and the static-only seeds form two
resampling strata. The formula uses the known denominator $d$; the raw
uncorrected through-origin regression is archived for comparison.

GLS fits in $H_m$ use its bootstrap covariance. The candidate curves
include a constant, $A/\sqrt m$, $(A+B\log m)/\sqrt m$ and an
intercept plus each of $1/\sqrt m$, $m^{-1/4}$, and
$(A+B\log m)/\sqrt m$. Only the fitted intercept can represent a
surviving root-width bias. Fit tables distinguish an intercept fixed to
zero by model choice from an estimated intercept, and report recentered
bootstrap lack-of-fit checks over both width windows. Separate signed
profile fits estimate the decay exponent of $S_m$. All intervals and
tests are pointwise. Six widths constrain the magnitude of $H_m$ over
this range and give extrapolations conditional on the selected model.

Run the commands from the `experiments/` directory.

```sh
OPENBLAS_NUM_THREADS=1 python gaussian_transfer_static.py --seeds 1024 --workers 5
OPENBLAS_NUM_THREADS=1 python gaussian_transfer.py
OPENBLAS_NUM_THREADS=1 python gaussian_transfer.py --reversed
```

## Comparison with mirrored initialization

The Gaussian and mirrored flow designs share PCG64 draws indexed by
seed. At a common total width, the mirrored initialization copies each
of the first $m/2$ independent draws into a sign-opposed pair. The direct
Gaussian-minus-mirrored comparison resamples each seed across all shared
widths and across both initializations. Separate strata preserve the
actual overlap of the Gaussian and mirrored static and flow samples.
The mirrored side uses its integrated static control and includes the
independent expansion to 96 flow clusters at $N=5$.

```sh
OPENBLAS_NUM_THREADS=1 python gaussian_transfer_comparison.py
OPENBLAS_NUM_THREADS=1 python gaussian_transfer_comparison.py --reversed
```

## Original signed Gaussian draws

At $m=524288$ the 1,024-seed estimates of $mS_{\rm static}$ are
−0.000574, −0.000458 and −0.000776, respectively. The following entries
report the total $H_m$ in units of $10^{-4}$. The six-width data retain
the sign of every estimate. [Cell measurements](../results/gaussian-cells.csv)
and [paired width contrasts](../results/gaussian-contrasts.csv).

| $N$ | Widest $H_m$ | Pointwise 95% interval | Four-widest $H_\infty$, intercept plus $1/\sqrt m$ | Pointwise 95% interval |
|---:|---:|---:|---:|---:|
| 3 | −0.246 | [−1.787, 1.307] | −0.677 | [−2.883, 1.588] |
| 5 | 0.288 | [−0.569, 1.179] | 0.043 | [−1.153, 1.261] |
| 7 | −0.555 | [−1.068, −0.043] | −0.947 | [−1.640, −0.314] |

At $N=7$ the fixed $S=A/m$ model yields a four-widest lack-of-fit
$p=0.018$. Allowing $(A+B\log m)/\sqrt m$ in the regression of $H_m$
gives an estimated intercept of $1.115\times10^{-4}$ with interval
$[-2.041,4.449]\times10^{-4}$. The signed-power exponent is 0.37 with
interval [−0.20, 3.00] on that window. The six-width fit
gives 0.475 [−0.125, 3.00]. These extrapolations leave the limiting
Gaussian root coefficient unresolved. [Root-width models](../results/gaussian-models.csv)
and [signed exponent fits](../results/gaussian-exponents.csv).

The paired Gaussian-minus-mirrored root contrast at the largest width
is $-0.529\times10^{-4}$ at $N=7$ with interval
$[-1.055,-0.019]\times10^{-4}$. The corresponding $N=3,5$ intervals
include zero. [Paired initialization contrasts](../results/gaussian-mirror-contrast.csv)

The root-width envelope
$\sqrt m\,(|S_{\rm static}|+\mathbb E|X(D-D_{\rm static})|/d)$
bounds the magnitude of the signed population $H_m$. The widest-to-smallest
envelope ratios are 0.0392 [0.0315, 0.0499], 0.0450 [0.0329, 0.0607],
and 0.0536 [0.0375, 0.0768]. The upper pointwise 95% envelope limits at
the largest width are 0.000851, 0.000380 and 0.000202. Each sum combines
a 97.5% two-sided interval for its static component with a 97.5% upper
limit for the mean absolute dynamic component. This drop in the bound
measures suppression without relying on cancellation of the signed mean.

## Global readout-sign pairs

All 2,544 original seed/grid/width combinations received an additional
full nonlinear run with the readout signs reversed. The bootstrap keeps
the two orientations together. Across every pair $X_++X_-=2$ and
the initialized circle means sum to zero within $10^{-11}$. An independent
check with mirrored networks of doubled total width agreed with averaged
static single-copy predictors to within $2\times 10^{-12}$ across two
seeds, every width and every grid (72 checks).

| $N$ | Widest sign-paired $H_m$, $10^{-4}$ units | Pointwise 95% interval | Four-widest inverse-model $p$ | Widest/smallest root-envelope ratio [95% interval] |
|---:|---:|---:|---:|---:|
| 3 | 0.072 | [−0.948, 1.143] | 0.569 | 0.0325 [0.0266, 0.0400] |
| 5 | 0.162 | [−0.491, 0.844] | 0.464 | 0.0400 [0.0309, 0.0518] |
| 7 | −0.367 | [−0.753, 0.003] | 0.105 | 0.0519 [0.0395, 0.0678] |

At $N=7$ the four-widest intercept plus $1/\sqrt m$ fit gives
$H_\infty=-0.585\times10^{-4}$ [−1.145, −0.022] in the same scaled
units. Adding the decaying logarithmic term shifts the intercept to
$+0.369\times10^{-4}$ [−1.820, 2.574]. All three four-widest signed
exponent intervals span the full search range [−1, 3]. The
sign-averaged estimator has the same expectation as the original signed
Gaussian regression. Its finite-width root envelope contracts sharply,
and the largest-width signed value is compatible with zero on all
three grids. The intervals on the extrapolated limit depend on the
chosen remainder model. [Paired cells](../results/gaussian-paired-cells.csv),
[width contrasts](../results/gaussian-paired-contrasts.csv),
[fitted root limits](../results/gaussian-paired-models.csv),
[exponents](../results/gaussian-paired-exponents.csv) and
[mirrored comparisons](../results/gaussian-paired-mirror-contrast.csv).

```sh
OPENBLAS_NUM_THREADS=1 python gaussian_transfer_check.py
```
