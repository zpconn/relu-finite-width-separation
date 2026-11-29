# Gaussian initialization and the ReLU boundary coefficient

The conditional one-face model predicts paired coefficients of 1.61136, 3.53486, 5.49876, 7.37427 and 9.24840 at the five original grid sizes. At width 524,288 each predicted shortfall lies inside its measured pointwise 95% interval. The predictions differ from the measured central estimates by 1.8% to 5.3%. The precision of the integral therefore supports a more precise statement than the finite-width measurements. [Numerical estimates](../results/gaussian-kink-summary.csv) · [All finite-width comparisons](../results/gaussian-kink-comparison.csv)

## Conditioning the force

On the odd regular grid of size $N$, let $C$ be the ReLU initialization covariance, $K_\tau$ the population training Gram, and $b_{\tau,N}$ its constant-mode population extension factor. With $y_i=1+\cos\theta_i$, draw $f_0\sim\mathcal N(0,C)$ and define
$$r_0=y-f_0,\qquad r(t)=e^{-tK_\tau/N}r_0,\qquad X=N^{-1}\mathbf1^\top r_0.$$
In particular $d=\mathbb E[X^2]=1+N^{-1}\sum_j C_{1j}$. Every Fourier component of $r_0$ enters the training force. A mirrored-zero start instead makes $r_0=y$ deterministic.

For the face normal to $x_i$ and either orientation, use the binary gates $g_j$ of the other nodes at that orientation. The signed velocities on its two sides are
$$u=N^{-1}\sum_{j\ne i} g_j (x_j\cdot x_i)r_j(t),\qquad v=u+s,\qquad s=r_i(t)/N.$$
The positive and negative readout branches follow $z_\pm'=\pm(u+sg_\pm)$ from $z_\pm(0)=\zeta$, with an attracting face retaining incoming mass. If $g_0=\mathbf1_{\zeta>0}$, the projected contribution of the face is
$$I=\int_{\mathbb R}\left[\operatorname{sgn}(\zeta)\int_0^\infty (u+sg_0)\,dt -\tfrac12(|z_+(\infty)|-|z_-(\infty)|)\right]d\zeta.$$
This formula retains the squared gate contribution during sliding. The normalized microscopic layer thickness supplies one factor $\tau|a|$. The hidden Gram supplies $\tau a^2$. Averaging over the Gaussian readout signs, magnitudes and the per-orientation normal density gives the single-copy coefficient
$$F_\tau(r_0)=\frac{N b_{\tau,N}\tau^2}{2\pi}\sum_{i,\mathrm{orientation}} I.$$
The candidate population slope uses $C_\tau^{\rm iid}=\mathbb E[X F_\tau(r_0)]/d$. For the paired statistic $D=N^2(Y_{1/2}-Y_2)$ the candidate leading shortfall is $(C_2^{\rm iid}-C_{1/2}^{\rm iid})/\sqrt m$. The unit-rate column below gives an additional single-copy prediction. [Projection identity and projected derivative](kink_projection.md)

For fixed grid size, the normalized empirical tube measure converges to a deterministic mark law jointly with the initial grid output. The characteristic depends on the common random limiting output through the residual trajectory. The transfer argument controls this dependence, simultaneous near-faces, and the expectation tails. The numerical integration tests the value of the resulting coefficient. [Fixed-grid transfer](gaussian-limit.md) and [independent proof audit](gaussian-proof-audit.md). The observed ratios $(C_2^{\rm iid}-C_{1/2}^{\rm iid})/N$ increase from 0.5371 to 0.8408 over these five grids. The Gaussian large-grid limit is open.

## Numerical integration and release of accumulated mass

For fixed $r_0$, each velocity is a sum of decaying real exponentials. Factoring out the slowest exponential and isolating the zeros of the derivative gives monotone intervals for root finding, recursively with one fewer term. The solver splits at the zeros of either velocity. It also partitions $\log(1+t)$ with spacing $h$ and sets $T=32/\lambda_{\min}$, where $\lambda_{\min}$ is the least grid eigenvalue of $K_\tau/N$. Inside each piece it integrates the exponential velocities analytically and transports the uniform density with those mean velocities. The method carries accumulated point masses explicitly.

If $u_k,v_k$ are the coefficients at decay rate $\lambda_k$, a bound on total travel is $B=\sum_k\max(|u_k|,|v_k|)/\lambda_k$. The whole-line integrand vanishes outside $[-B,B]$. After transporting unit density on this interval, one recovers $I=B\int_0^T s\,dt-(M_+-M_-)/2$ from the absolute first moments $M_\pm$. Thus thin intervals between neighboring zeros remain resolved even if their duration is smaller than the ordinary mesh.

An attracting-to-repelling sign switch at a fixed orientation needs both $u(t)=0$ and $s(t)=0$. At every finite $t$, these are independent linear conditions on $r_0$. The corresponding linear rows include $e_i$ and the nonzero combination of other nodes in $u$, both acted on by the invertible matrix exponential. Over time the incidence set has dimension $N-1$ in $\mathbb R^N\times[0,T]$. Its projection to $r_0$ has Lebesgue measure zero. The initialization covariance on the tested odd grids is positive definite. This excludes the simultaneous sign-switch mechanism almost surely under the continuous Gaussian law. The code counts every time a repelling step starts with accumulated mass at zero. All production counts were zero. An ordered-perturbation argument establishes almost-everywhere uniqueness of the limiting Gaussian trajectories, including repeated visits to a face. For deterministic symmetric targets exact ties can occur, and the mirrored calculation records distinct continuations. [Gaussian uniqueness](gaussian_regularity.md) · [Transport solver](../gaussian_kink.cpp) · [Mirrored release conventions](kink_projection.md)

The coefficient averages use 16 independently scrambled Sobol nets. Each contains 4,096 Gaussian draws and their sign reversals, for a total of 131,072 residuals per grid. The constant Fourier coordinate comes first and the remaining real coordinates follow decreasing initialization variance. The reported half-width uses the standard error of the 16 scramble estimates with the Student $t_{15}$ quantile. It is an empirical randomized-cubature precision estimate. The matched changes from 1,024 to 4,096 draws per net ranged from 0.000022 to 0.00237 in absolute value. [Sampling implementation](../gaussian_kink.py) · [Per-scramble output](../results/gaussian-kink-iid-refined.csv)

| $N$ | $C_{1/2}^{\rm iid}$ | $C_1^{\rm iid}$ | $C_2^{\rm iid}$ | Paired coefficient ± cubature half-width | Predicted shortfall at 524,288 | Measured shortfall [95% interval] |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 0.487304 | 1.12348 | 2.09867 | 1.61136 ± 0.00012 | 0.0022254 | 0.0022799 [0.0020949, 0.0024682] |
| 5 | 1.22108 | 2.67813 | 4.75594 | 3.53486 ± 0.00042 | 0.0048819 | 0.0051171 [0.0046320, 0.0056496] |
| 7 | 2.02355 | 4.29500 | 7.52231 | 5.49876 ± 0.00056 | 0.0075942 | 0.0074569 [0.0066743, 0.0082929] |
| 9 | 2.81918 | 5.87176 | 10.1934 | 7.37427 ± 0.00112 | 0.0101844 | 0.0098322 [0.0087659, 0.0107849] |
| 11 | 3.62875 | 7.46425 | 12.8771 | 9.24840 ± 0.00123 | 0.0127727 | 0.0121328 [0.0106498, 0.0135630] |

The main time spacing was $h=0.0175$. Matched small-net averages changed by at most 0.000102 on refining $h=0.035$ to 0.0175, and by 0.0000255 on refining to 0.00875. Extending $T$ to $48/\lambda_{\min}$ changed a small-net paired result by at most $2.3\times10^{-14}$. An independent adaptive solver integrated the scalar characteristics and their initial-position preimages on 30 individual multimode faces. Maximum absolute face-integral discrepancies at $h=(0.07,0.035,0.0175,0.00875)$ were $(1.92\times10^{-4},4.79\times10^{-5},1.20\times10^{-5},3.00\times10^{-6})$. A constant-residual test also evaluated the analytic $b_{\tau,N}\tau^2/(8\pi\lambda_0^2)$ on all 15 grid/rate combinations. These comparisons measure integration accuracy on the tested inputs. [Independent scalar solver](../gaussian_kink_check.py) · [Face comparisons](../results/gaussian-kink-faces.csv)

The measured paired interval resamples network seeds jointly in numerator and denominator, retaining the original sample sizes of 200, 128, 96, 64 and 48. At the largest width all ten single-copy predictions also lie inside their pointwise intervals. For $m=512,2048,8192$, every paired prediction lies outside its pointwise interval. The finite-width corrections are visible at those widths. At the largest width, the independent-width, refined and statically controlled data at $N=3,5$ yield 0.0022447 [0.0021326, 0.0023535] and 0.0048775 [0.0045431, 0.0052099], also consistent with the predictions. [Empirical comparison code](../gaussian_kink_summary.py) · [Independent-width experiment](refinement.md) · [Reproduction commands](../REPRODUCE.md)

## Matched-network comparison

A sharper check evaluates $F_\tau$ on each trained network's own initial nodal residual. We reconstructed $r_0$ and the empirical static endpoint $Z_\tau$ from the retained PCG64 seed, checking the original reported $X$ and initial population mean on every draw. For one copy the observed and predicted variables are
$$A_\tau=\frac{X}{d}\sqrt m\,N^2(Y_\tau-Z_\tau),\qquad B_\tau=\frac{X}{d}F_\tau(r_0).$$
The paired columns use $A=A_2-A_{1/2}$ and $B=B_2-B_{1/2}$. This comparison removes static disorder from the trained endpoint and compares dynamic shifts under the same initial grid output. Finite-width variation of $r_0$ is retained in both terms. The reported intervals resample the seed-level difference $A-B$, with 4,096 bootstrap replicates. [Reconstruction](../gaussian_kink_matched.py) · [4,200 reconstructed initializations](../results/gaussian-kink-matched.csv) · [All 180 comparisons](../results/gaussian-kink-matched-summary.csv)

| $N$ | Mean $A$ | Mean $B$ | Mean discrepancy [pointwise 95% interval] | Correlation of $A,B$ | $\mathrm{Var}(A)/\mathrm{Var}(A-B)$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 1.6441 | 1.6861 | −0.0420 [−0.0618, −0.0220] | 0.9957 | 102.4 |
| 5 | 3.3956 | 3.5040 | −0.1085 [−0.1860, −0.0321] | 0.9882 | 39.9 |
| 7 | 5.3081 | 5.5440 | −0.2359 [−0.3822, −0.0999] | 0.9920 | 48.7 |
| 9 | 6.8453 | 7.2555 | −0.4103 [−0.7526, −0.1174] | 0.9898 | 26.0 |
| 11 | 9.2269 | 9.6234 | −0.3965 [−0.7071, −0.1136] | 0.9954 | 80.8 |

The table uses the original $m=524288$ networks at Heun step 0.25. Each mean discrepancy is negative and its interval excludes zero. At $m=512$ the corresponding discrepancies are −0.235, −0.642, −1.929, −2.648 and −3.999. The leading model tracks the large variation among the widest individual networks, and the matched comparison resolves a smaller systematic discrepancy beyond the leading term. Its size includes any remaining finite-step error. On independent-width data at step 1/32 and $m=524288$, the mean discrepancies are −0.0182 [−0.0375, 0.00056] at $N=3$ and −0.0972 [−0.1638, −0.0328] at $N=5$. The first table's population calculation and Table 5's raw ratio use different estimators and have different sources of uncertainty from this matched test.

A sensitivity analysis fits the matched mean discrepancy across the three or four largest original widths to $a+b m^{-\gamma}$. Generalized least squares uses the sample covariance across widths, with that weight matrix fixed during the nested-seed bootstrap. If $\gamma=1/4$, all ten pointwise intervals for the extrapolated intercept $a$ include zero. If $\gamma=1/2$, the four-width fit at $N=3,5,7$ excludes zero, as does the three-width fit at $N=3,9$. The available widths distinguish the measured finite-width discrepancies from zero more clearly than they determine their limiting value or exponent. [Correction-model sensitivity](../results/gaussian-kink-matched-fits.csv)
