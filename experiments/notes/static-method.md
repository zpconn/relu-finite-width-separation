# Frozen empirical tangent kernel (1C)

The paired seed uses the predecessor’s NumPy PCG64 stream with entropy
`[229731, seed, 0]` and successive standard-normal triples $(a,w_1,w_2)$.
Each smaller width is a prefix. At $N=3,5,7$ the experiment uses 200, 128
and 96 seeds, respectively. Run from the `experiments/` directory with NumPy installed.

```sh
OPENBLAS_NUM_THREADS=1 python static_validate.py
OPENBLAS_NUM_THREADS=1 python static_ntk.py
```

## Exact observable

Let $Q=\mathbf1/N$ be a column vector. For a single neuron, write
$h_i=(w\cdot x_i)_+$, $g_i=1_{w\cdot x_i>0}$, $R=|w|$,
$G_{ij}=x_i\cdot x_j$. Define the training Gram matrix, population row,
and conditional prediction covariance as follows.

$$
K_{j,\tau}=hh^T+\tau a^2(gg^T)\odot G,\quad
q_{j,\tau}=(R+\tau a^2/R)h^T/\pi,\quad C_j=a^2hh^T.
$$

The population row follows by differentiating the circle mean $R/\pi$.
Write bars for empirical averages over neurons. With
$P_m=\bar q\bar K^{-1}$, the trained predictor has circle mean
$Z_m=Q_{\rm circ} f_0+P_m(y-f_0)$. The implementation uses an ordinary
linear solve and checks positive definiteness for each sampled matrix.
The observations $X=1-Q^Tf_0$ and
$D=N^2(Z_{m,1/2}-Z_{m,2})$ reproduce the predecessor’s regression design.
`raw_shortfall` uses the through-origin slope on the realized draws.

## Resolving a small signed bias

A finite seed estimate can fail to resolve a deterministic $1/m$ bias amid
$1/\sqrt m$ fluctuations. The following variance reduction integrates out
all readout signs conditional on $(|a_j|,w_j)$. Those signs enter $f_0$
and leave the empirical Gram matrices and population rows invariant.

Write $K=\mathbb E K_j$, $q=\mathbb E q_j$, $P=qK^{-1}$,
$C=\mathbb E C_j$, and let $[B]$ denote $B_{1/2}-B_2$. The circular grid
makes $N^2[P]=c_N Q^T$. Consequently the exact conditional expectation
of $X(c_NX-D)$ is

$$
T=-N^2[P_m-P]\,(y+\bar C Q).
$$

Define $B=(\bar q-P\bar K)K^{-1}$. Its mean is zero by linearity.
The adjusted score adds $N^2[B](y+CQ)$ to $T$. Dividing its sample mean
by $d=1+Q^TCQ=\mathbb E X^2$ estimates the population slope shortfall
with an exactly known denominator. Adding $X(D_{\rm static}-D_{\rm flow})$
to each adjusted static score gives the corresponding unbiased control
for the nonlinear flow shortfall whenever the same weights were used.
This paired adjustment is valid for any activation with its own $P,C,K,q$.

## Predicted static prefactor

On a neighborhood of the positive definite population moment matrix the
Taylor expansion has second-order terms
$P_m-P=B-B(\bar K-K)K^{-1}+O(\|\delta\|^3)$, where $\delta$ is the
vector of deviations of the empirical moments. Define
$B_j=(q_j-PK_j)K^{-1}$. Independence yields the following coefficient
of $1/m$ in the expectation of the Taylor polynomial for the shortfall.

$$
A_N=-\frac{N^2}{d}
\left[\mathbb E\left(
B_j \{C_j Q-K_jK^{-1}(y+CQ)\}
\right)\right].
$$

The implementation splits the angular integral at every grid gate boundary.
It integrates $R^2/2$ against the exponential density with a three-point
Gauss–Laguerre rule and $a/\sqrt2$ against the Gaussian weight with
four-point Gauss–Hermite. Both rules are exact for the polynomial degrees
present. Increasing each angular sector’s Gauss–Legendre order from 12
to 24 changes these results by less than $10^{-12}$.

| $N$ | $A_N$ |
|---:|---:|
| 3 | 0.463342072 |
| 5 | 0.831207962 |
| 7 | 1.287731404 |

This expansion describes sampling around an invertible population kernel.
An unconditional asymptotic theorem also needs control on atypically
ill-conditioned draws and a convention for singular draws. Singular draws
have positive probability for finite $m$, since all directions may land
in one gate sector. The experiment records the ordinary solve on its draws.

## Reproducible checks

`static_validate.py` compares the trained prediction to a direct Jacobian
solve with 8,192-point population integration, enumerates all 512 readout
sign configurations for a nine-neuron network, and checks angular quadrature.
The raw CSV includes both copy means, $X$, $D$, $c_N$, the three score
components and the exact denominator. The summary reports signed shortfalls
and pointwise 95% bootstrap intervals from 4,096 seed resamples. Reusing the
same bootstrap indices across widths preserves their dependency.

## Sweep outcome

All 2,544 paired solves completed. Every sample’s $X$, initial circle mean
and kernel slope agree with the matching predecessor row to within
$3\times10^{-12}$. Every raw static shortfall interval contains zero.
At the widest measured network the variance-reduced estimates of
$m S_m$ are as follows.

| $N$ | $m S_m$ at $m=524288$ | Pointwise 95% interval |
|---:|---:|---:|
| 3 | 0.455 | [0.222, 0.686] |
| 5 | 0.892 | [0.211, 1.584] |
| 7 | 0.971 | [−0.258, 2.216] |

All three intervals include the Taylor predictions. At $N=5,m=2048$ and
$N=7,m=512$, the estimated scaled shortfalls exceed their respective
Taylor predictions even at the lower endpoint of the pointwise interval.
These two measurements test the limiting coefficient at finite widths.
At $m=524288$ the static point estimates are between $0.9$ and
$1.9\times10^{-6}$, whereas the predecessor’s full-flow shortfalls
at the same widths and grids range from $0.00228$ to $0.00746$.

A second variance control is available in `results/1c/quadratic.csv` from
`python static_ntk.py --quadratic`. Its adjusted numerator subtracts the
sample quadratic Taylor term and adds back its exact mean $d A_N/m$.
This recentering uses independence of neurons and does not assume that
the Taylor remainder has zero mean. It isolates the finite-width remainder
in the static measurement. For a check independent of the predicted
coefficient, use the first-order controlled estimates in the table above.

## Activation sweep control for 1B

```sh
OPENBLAS_NUM_THREADS=1 python static_activation_check.py
OPENBLAS_NUM_THREADS=1 python static_activation.py --seeds 32 --workers 3
```

For activations beyond ReLU, `static_activation.py` estimates the mean of
the quadratic control directly from the sample diagonal. At each learning
rate define the column
$U_j=(C_j-C)Q-(K_j-K)K^{-1}(y+CQ)$ and the row
$B_j=(q_j-PK_j)K^{-1}$. Their empirical product $\bar B\bar U$ equals
the quadratic term. Subtracting
$m^{-2}\sum_{i\ne j}B_iU_j$ removes its off-diagonal part. Independence
and centering give this subtraction exactly zero expectation for every
$m$. Computing the product of sums and correcting for the diagonal takes
linear time in width. Both learning rates share the same neurons.
The test checks all activation families against explicit single-neuron
Jacobians and the dense off-diagonal sum. The CSV contains 32 seed scores
per activation, grid, and width. To apply the control to the nonlinear
measurements, use the activation’s own $X$, $D_{\rm static}$ and
`EX2` when adding the dynamic shift.

### Mirrored frozen-gate comparison

`frozen/mirror_control.py` implements the single-copy static control
when $f_0=0$ exactly and each of the $m/2$ independent neurons is mirrored
with the opposite readout sign. The target is $1+\cos u$. With the same
$B_j$ as above, the exact second-order expectation for
$Z_{\rm static}-Z_{\infty}$ is
$-(2/m)\mathbb E[B_j K_j K^{-1}y]$. The factor of two counts dependent
partners. Subtracting the centered quadratic sample term retains the
expectation of the full static endpoint.

The integrand uses the Gaussian moments $\mathbb E R^2=2$,
$\mathbb E R^4=8$, $\mathbb E a^2=1$, and $\mathbb E a^4=3$.
On each active-gate sector it is a trigonometric polynomial of degree at
most four. Nine fixed-mask evaluations recover its Fourier coefficients,
which are integrated over that sector by their exact antiderivatives.
The resulting $m N^2$-scaled single-copy coefficients for the slow and
fast learners are $(-0.9321115,-0.3125809)$, $(-2.2263228,-1.1802172)$,
and $(-4.4010839,-2.6024514)$ for $N=3,5,7$, respectively. At the
widest width, across 256 shared draws, the across-seed standard deviations
for the six single-copy cells decrease by factors of 135–218 relative
to centering only the linear term.

```sh
OPENBLAS_NUM_THREADS=1 python frozen/mirror_control.py
```
