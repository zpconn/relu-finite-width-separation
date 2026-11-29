# Initial-kernel feedback and the original 12-family extrapolation

The original 12 families gave a two-width intercept 0.002953 below the independent 64-family estimate at the same integration step. Eleven of the twelve lie below the 64-family mean. Removing any one original family leaves a gap between −0.003259 and −0.002290. Additional controls for the initial empirical Gram and the circle prediction row removed little of this difference. Their apparent precision gain in the 64 development families did not reproduce in the separate 32-family comparison. [Seedwise values](../results-next/n3-feedback-controls-families.csv) · [Control results](../results-next/n3-feedback-controls-summary.csv)

## Matched observable and controls

At each width let $F_m$ be the fast ($\tau=2$) minus slow ($\tau=1/2$) coefficient estimate, after the previously specified linear, off-block quadratic, and centered microscopic controls. We use $J=2F_{2^{25}}-F_{2^{23}}$, always with the tight stop, step $1/128$, and the mirrored $1+\cos$ target. This finite-width observable equals the limiting coefficient under an exact constant-plus-inverse-root extrapolation. Its sampling uncertainty does not measure the error in that extrapolation. [Initial estimator](../boundary_transport_precision.py) · [Width model comparisons](n3-width-design.md)

A change in the initial kernel can alter the trajectory of the deficit and the projected flux even after the static predictor has been corrected. To capture its first-order effect, take the reflection-even basis $V=(1,\sqrt{2}\cos\theta)$, orthonormal under the three-point mean $Q_3$. Reflection through the target maximum preserves the law and reverses the sine mode. For an independent initial pair representative $(a,w)$ put $h_i=[w\cdot x_i]_+$, $g_i=1_{w\cdot x_i>0}$, $R=|w|$, $H_j=Q_3[V_j h]$, and $G_j=aQ_3[V_jg x]$. Each pair contributes ten coordinates:

- The three distinct entries of $H_jH_k$ and three of $G_j\cdot G_k$. These are the projected readout and hidden contributions to the normalized training operator.
- Both coordinates of $RH/\pi$ and $a^2 H/(\pi R)$. These are the projected readout and hidden contributions to the circle row.

The Gaussian expectations of the two matrices are $V^\top K_{\mathrm{readout}}V/9$ and $V^\top K_{\mathrm{hidden}}V/9$, where the $K$ matrices have the unnormalized pairwise grid-kernel entries. The two row expectations are $(2/\pi^2,0)$ and $(1/\pi^2,0)$. Subtracting these expectations from each empirical vector defines $X_m$ with exact mean zero. An initialization-only pass through the original seed streams supplied $X_m$ for five nested widths in every family. All ten coordinates agree with direct NumPy sums on an independent small sample, and the largest discrepancy in reproducing an archived first-order static control is $1.64\times10^{-13}$. [Moment generator](../n3-feedback-controls.py) · [Moment implementation](../n3-feedback-controls.cpp) · [Centered moments](../results-next/n3-feedback-controls-moments.csv)

The primary correction treats $2X_{2^{25}}-X_{2^{23}}$ as the predictor of $J$. This imposes a common local derivative with respect to the initial operator across both widths. Fit a ridge regression at penalty 0.25 with unit-variance training columns, a free training intercept, and squared-error loss averaged over training families. The fitted intercept is discarded. On each test family subtract the fitted slope times its raw, population-centered predictor. Conditional on the training set, this correction has zero mean. Its construction and the fit never take the theoretical limiting coefficient as an input.

The width-pooled sensitivity check fits one common slope to all five width-specific $F_m$ observations, centering the response separately by width and multiplying both response and predictor by $\sqrt m$. An archive-only check uses the existing two rates and two widths, each with $\sqrt m$ times the linear control, $m$ times the quadratic control and $m^{1/4}$ times the centered microscopic flux. A fourth fit combines the primary Gram and archived predictors. All fits use the same penalty. We fixed the Gram specifications before examining their associations on the validation families. The three groups use seeds 24–35, 36–99 and 100–131. For every external prediction the slope is frozen at the fit on 36–99. For those 64 families themselves each prediction uses the other seven of eight folds, with the whole nested trajectory retained in its family. [Regression and interval calculation](../n3-feedback-controls-analysis.py)

## Held-out precision

The entries below are ratios of the corrected to original across-family standard deviation. A ratio below one means the correction reduced observed sampling spread.

| Correction | Original 12 | Eight-fold development 64 | Independent validation 32 |
|---|---:|---:|---:|
| Tied Gram and circle row | 1.164 | 0.935 | 1.055 |
| Width-pooled Gram and circle row | 1.343 | 0.885 | 1.129 |
| Archived controls | 1.102 | 1.116 | 1.015 |
| Tied Gram and archived controls | 1.208 | 1.033 | 1.109 |

The validation mean moves from 1.305588 to 1.305260 under the primary correction. The standard error increases from 0.000531 to 0.000560. The descriptive paired-bootstrap 95% interval for the SD ratio on these 32 new families is [0.852, 1.294]. The original 12 mean rises by 0.000247 and the development cross-fitted mean falls by 0.000131, leaving a gap of 0.002575. These controls do not justify a tighter independent interval or a change in the estimator. The development spread summarizes predictions from overlapping training folds; we give no Student interval for those corrected means. [All estimates and uncertainty intervals](../results-next/n3-feedback-controls-summary.csv)

## Which part of the old estimate was low?

We decomposed $J$ into the measured radial curvature $9\sqrt m\,\Delta\mathrm{radial}$ at each width and the complementary tangent term with all original controls. Applying the same width weights to both makes the decomposition exact seed by seed. The old-minus-development gap in radial curvature was −0.000878, or 30% of the total point difference. The tangent contribution was −0.002075, or 70%. In the initial-radius bins $R<1/64$, $1/64\le R<1/2$ and $R\ge1/2$, the respective differences were −0.000535, −0.000327 and −0.000016. [Radius bins and group differences](../results-next/n3-feedback-controls-decomposition.csv)

| Old 12 minus development 64 | Difference | Standard error | Pointwise Welch 95% interval |
|---|---:|---:|---:|
| Total | −0.002953 | 0.000972 | [−0.004985, −0.000920] |
| Radial curvature | −0.000878 | 0.001072 | [−0.003166, 0.001410] |
| Controlled tangent | −0.002075 | 0.001244 | [−0.004704, 0.000554] |

Radial and tangent fluctuations are negatively correlated within each cohort (−0.69 in the original 12, −0.50 in the development 64 and −0.56 in the validation 32). Each individual contribution has wider uncertainty than the total. Family 24 is the largest negative deviation, with the two components contributing about equally; in families 25 and 26 the radial contribution offsets part of the tangent deviation. This supports a distributed cohort difference, while leaving the size of either component's contribution imprecise. The comparisons are retrospective and conditional on the integration step and width extrapolation. [Matched family measurements](../results-next/n3-feedback-controls-families.csv)
