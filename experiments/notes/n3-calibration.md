# Three-node calibration of the finite-network limit

We revisited the previous independent 12-family extrapolation on the same networks, then tested its extrapolation rule on newly initialized networks. Throughout, $F(m)=\sqrt m\,S_m(3)$ is the signed coefficient-scale shortfall of the mirrored network with target $1+\cos u$. The reference limit is 1.3047150202. A change in the hidden-state integration step and a change in the assumed dependence on width are different corrections. All intervals are pointwise. [Previous precision test](boundary_transport_precision.md) · [Registered follow-up](NEXT-OBJECTIVE.md)

## Resolving the numerical endpoints

On the 12 original families, the estimator $2F(2^{25})-F(2^{23})$ gave 1.302207 at physical Heun step $1/64$. At steps $1/128$ and $1/256$ it gives 1.302092 and 1.302034. The latest two increments extrapolate to 1.301977 at zero step. An independent coupled solver resolves crossings and sliding exactly for each frozen midpoint drive and updates that drive from the actual network. Applying its correction to all 12 corresponding Heun networks gives **1.301975 [1.300126, 1.303825]**. Explicit Heun chattering had raised the old estimate by 0.000232 [0.000197, 0.000267]. [Matched five-width ladder and fourfold substeps](n3_step.md) · [Independent event calculation](n3_event.md)

Continuing the event-aware networks after their numerical stopping times through $t=192$ moved the residual-projected contrast by at most $5.79\times10^{-12}$. For the tested endpoints an energy bound limits the total possible change through the predecessor's horizon $H=1027$ to $1.51\times10^{-6}$ on the coefficient scale. Both alternative admissible release choices gave identical endpoints on the 24 tested configurations. Among the 12 original families, the excess moving-row contribution from pairs that reached at least two faces, after subtracting their own single-face control, contributed −0.001211 [−0.003442, 0.001020] to the extrapolation. The interval admits zero and the historical gap. This is a decomposition of those particular trajectories; removing those neurons would change the residual driving the others. [Horizon bounds and selection audit](n3_event.md)

## What changes across independent samples

At the same step $1/128$, the original 12-family two-width estimate was 1.302092. A new 64-family estimate of the identical quantity was 1.305045. The old-minus-new difference was −0.002953 [−0.004870, −0.001266], with a two-sided seed-label permutation $p=0.0149$. The old families averaged *above* the new families at $2^{23}$ and *below* them at $2^{25}$. Subtracting the first width and doubling the second magnified that difference. Eleven of twelve old intercepts were below the new sample mean. At $1/128$ this observed cohort difference alone is larger in magnitude than the original extrapolation gap. It supplies direct evidence of sampling sensitivity. [Matched cohort contrasts](../results-next/n3-cohort-contrast.csv)

The exact circle readout splits into an initial tangent-plane readout and the remaining radial curvature for every neuron. The old-minus-new extrapolation difference splits into −0.000878 [−0.002861, 0.001144] from radial curvature and −0.002075 [−0.004396, 0.000295] from the controlled tangent contribution. The two components are negatively correlated within each cohort. Their separate intervals are too wide to assign the effect to one mechanism. Supplementary controls trained on the initial empirical Gram or the circle row did not improve precision on an independent group of 32 families. [Independent control validation](n3-feedback-controls.md)

## Width models and forecasts

We fitted a free intercept on widths $2^{17},2^{19},2^{21},2^{23},2^{25}$ using 64 new seed families. Fits use generalized least squares in the original signed coefficient units. The covariance and pointwise percentile intervals resample entire width series by seed. The primary step is $1/128$; a separate matched ladder provides estimates at $1/256$ and a linear zero-step extrapolation. Explicit event checks test that last approximation. We archived the predicted independent width $2^{27}$ before evaluating it. [Prospective design](n3-width-design.md) · [All estimates and minimum-width windows](../results-next/n3-width-models.csv) · [Per-width signed residuals](../results-next/n3-width-residuals.csv)

| Correction to the fitted limiting intercept | All-five-width zero-step intercept [95%] | Residual $\chi^2$ / degrees of freedom |
|---|---:|---:|
| $b/\sqrt m$ | 1.304131 [1.303533, 1.304745] | 4.81 / 3 |
| $b m^{-\gamma}$ | 1.306817 [1.304105, 1.313700] | 0.28 / 2 |
| $b/\sqrt m+c/m$ | 1.304644 [1.303800, 1.305414] | 1.66 / 2 |
| $b\log(m)/\sqrt m$ | 1.305060 [1.304396, 1.305745] | 1.30 / 3 |
| $(b+c\log m)/\sqrt m$ | 1.305747 [1.304070, 1.307337] | 0.49 / 2 |

The free power is 0.350 [0.205, 0.500] for the *subleading* correction. Dropping the smallest width changes the free-power intercept to 1.307044 [1.303907, 1.316761]; with three widths the power model has as many parameters as measurements. Its interval then spans 1.30355–1.38131. A small residual at observed widths gives little information about that extrapolation. All five listed models predicted the held-out $2^{27}$ mean within the uncertainty of their independent forecast differences. At $h=1/128$ the new 32-family mean was 1.303066 [1.302803, 1.303352]. [Forecast checks](../results-next/n3-134m-forecast-validation.csv) · [Measured holdout](../results-next/n3-134m-calibration.csv)

The circle readout yields a quantitative candidate for curvature. In the intermediate range $\epsilon |a|\ll \|w\|\ll1$, where $\epsilon=m^{-1/2}$, the cubic contribution of translating the radial norm integrates against $d\|w\|/\|w\|$. At a gate face one adds the excess of the squared terminal normal coordinates over the fixed-mask translations. For the frozen residual trajectory the resulting coefficient of $\epsilon\log(1/\epsilon)$ in $F$ is $L=-2.942395817$ for the cosine target. A direct nonlinear evolution of individual shells gives −2.942170. An independent calculation using constant-label nonlinear continuum endpoints gives −0.613088 against −0.613111. Transferring the exact logarithmic coefficient to the random finite network requires a quantitative signed feedback estimate beyond the proved leading law. We report results with the predicted $L$ alongside extrapolations with both amplitudes free. [Derivation, constants and independent shell tests](n3-log-audit.md)

At $2^{27}$ the event-corrected mean is 1.302945 [1.302682, 1.303230]. Linear extrapolation in $1/\sqrt m$ from $2^{25}$ and $2^{27}$ gives 1.304144 [1.303595, 1.304679]. Removing the candidate logarithmic term first gives 1.304497 [1.303947, 1.305031]. The latter covers the reference, but its interval extends beyond the original relative precision margin of 0.05%. The subsequent width $2^{29}$ is an independent test of that remaining extrapolation. [Held-out step corrections](../results-next/n3-width-holdout-event.csv) · [Largest-width design](n3-high-width-design.md)


## A direct test of curvature

For any three successive fourfold widths, the change between consecutive two-width intercepts equals $D(m)=F(m)-3F(4m)+2F(16m)$. Both the unknown limiting coefficient and the amplitude of a pure inverse-root correction cancel. We measured these changes at starting widths $2^{15},2^{17},2^{19}$ on 256 new independent seed families. Expressing each in units of the local log coefficient, $-2D(m)\sqrt m/\log 2$, gives −3.737, −1.984 and −2.340. Their individual intervals include zero. Adjacent contrasts have negative correlations of −0.556 and −0.447, because each shared width enters with opposite signs. A supplementary joint test of three zero means gives $p=0.00982$. The equally weighted mean is −2.687 [−4.287, −1.087]. Halving the Heun step changes the three local estimates by −0.017, +0.031 and −0.003.

The joint evidence identifies departure from a single inverse-root correction across these smaller widths. It agrees with the annular sign without isolating a unique functional form. The candidate log term predicts a downward bias of 0.000704 in the original $2F(2^{25})-F(2^{23})$ intercept. Sampling variation at the historical widths was larger. [Prospective curvature comparison](n3-curvature-design.md) · [Paired estimates and intervals](../results-next/n3-curvature-summary.csv) · [Joint test](../results-next/n3-curvature-joint.csv)

## Independent calibration at 536,870,912 neurons

We trained 64 new Gaussian families at three fourfold widths and checked both learning rates against an event-aware integrator on the first six families at all three widths. The largest network contains 268,435,456 independent mirrored pairs. After subtracting the measured step error the direct means at 33.55M, 134.22M and 536.87M were 1.301335, 1.302826 and 1.303682. The last has a 95% interval of [1.303588, 1.303775]. It still lies below the infinite-width prediction. [Exact finite networks](../results-next/n3-width-537m.csv) · [Event checks](../results-next/n3-width-537m-event.csv)

| Extrapolation from the independent 64 families | Event-corrected intercept [95%] |
|---|---:|
| Inverse root, two largest widths | 1.304538 [1.304343, 1.304729] |
| Independently predicted annular term and fitted inverse root, two largest widths | 1.304714 [1.304519, 1.304905] |
| Fitted inverse root and logarithmic term, all three widths | 1.304758 [1.304092, 1.305408] |
| Fitted inverse root and inverse width, all three widths | 1.304611 [1.304275, 1.304934] |

All four pointwise intervals cover 1.304715. The external tolerance is [1.304063, 1.305367]. Three intervals are inside it. The upper endpoint of the unrestricted three-width logarithmic fit exceeds it by 0.000041. For the independently predicted annular correction the point estimate is within one part per million of the reference. Its interval still reflects model-conditioned sampling uncertainty. The independent nonlinear continuum calculation gives 1.304690. [Calibration comparisons](../results-next/n3-537m-calibration.csv)

The 2.147-billion-neuron design uses an independent cohort and makes the unrestricted three-width coefficient its primary limit comparison. At the common physical step of 1/256, the four models above predicted a direct finite-network mean of 1.304166, 1.304210, 1.304222 and 1.304194 respectively. This test compares independent, genuinely finite-network means while holding the time step fixed. [Prespecified design](n3-2b-design.md) · [Forecasts computed from the 537M cohort](../results-next/n3-2b-forecasts.csv)


## A pooled check of the historical gap

The observed old-minus-reference gap can be written as a sum of four measured differences on the coefficient scale. At each endpoint of this comparison the two-width extrapolation has the same weights, $2F(4m)-F(m)$. The independent means at each width pool fresh families according to the number observed, with the available shared event corrections. A joint bootstrap preserves both shared seeds and shared time-step corrections.

| Contribution | Estimate [95%] |
|---|---:|
| Original Heun minus event-aware result on the same draws | +0.000232 [+0.000203, +0.000264] |
| Historical cohort minus independent networks at the same two widths | −0.002516 [−0.004429, −0.000932] |
| Independent original-width intercept minus independent largest-width intercept | −0.000007 [−0.000679, +0.000673] |
| Independent largest-width inverse-root intercept minus the reference | −0.000217 [−0.000417, −0.000024] |
| **Total historical gap** | **−0.002508** |

The second term is the dominant measured difference. Its magnitude and direction are also visible in the same-step 12-versus-64 comparison. Curvature is detectable across the wider dataset, but the estimated change between these particular two-width extrapolators has an interval containing zero. Thus the data do not justify attributing most of the historical discrepancy to curvature. This decomposition uses every independent family available at each width; the 64-family, completely matched largest-width comparison above gives a slightly different point estimate. [Four-term decomposition](../results-next/n3-gap-decomposition.csv) · [Joint widths and covariances](../results-next/n3-joint-covariance.csv)


## Measuring sampling fluctuation and extrapolation bias at the original widths

We repeated the *same* historical two-width estimator on 512 additional independent families, using all 2,048 registered rate–width endpoints. This estimates the ensemble mean of the original estimator without fitting any new width law. At $h=1/128$ it is 1.304273. Applying the independent matched event correction gives **1.304154 [1.303833, 1.304475]**. A correction estimated by time-step halving instead gives 1.304158. The difference between these time corrections is 0.0000045.

| Component of the published old-minus-reference gap | Estimate [pointwise 95%] |
|---|---:|
| Heun step error in the original 12 families | +0.000232 [+0.000204, +0.000264] |
| Original 12-family estimate minus the new ensemble estimate, at the same widths and corrected step | −0.002179 [−0.003970, −0.000709] |
| Ensemble mean of the original two-width extrapolator minus 1.304715 | −0.000561 [−0.000882, −0.000240] |
| **Sum** | **−0.002508** |

The three terms telescope on every joint bootstrap draw. Relative to the event-corrected historical deficit of 0.002740, their point estimates assign about 80% to the historical sampling fluctuation and 20% to finite-width extrapolation bias. Those percentages are descriptive and carry sampling uncertainty. The positive time-step bias concealed part of both effects. The smaller-width curvature test independently rejects a pure inverse-root description, and the separately predicted annular bias of −0.000704 is inside the interval for the measured extrapolation bias. These results identify two contributions to the old gap without assuming the entire random network has the annular law. [Fresh historical-width networks](../results-next/n3-historical-precision.csv) · [Joint decomposition and numerical sensitivities](../results-next/n3-historical-precision-decomposition.csv)


## Independent decision at 2,147,483,648 neurons

At $m=2^{31}$ the 64 independent networks measured $S_m=2.8144\times10^{-5}$ at $h=1/256$, or $F(m)=1.304225$ [1.304153, 1.304298]. The finest zero-step correction gives a direct finite-width value of **1.304161 [1.304086, 1.304237]**. This direct observation remains below the predicted limit. All four precomputed same-step forecasts from the preceding independent cohort are compatible with it. The forecast with free inverse-root and logarithmic amplitudes missed the observed finite-width mean by 0.0000032. [Registered predictions and held-out errors](../results-next/n3-2b-forecast-validation.csv)

The primary three-width combination $F(2^{27})-4F(2^{29})+4F(2^{31})$ cancels the inverse-root and logarithmic corrections with both amplitudes free. At $h=1/256$ it is 1.304901. Two successive halvings give matched shifts of −0.0000336 and −0.0000174. Correcting using both gives **1.304832 [1.304439, 1.305226]**. The interval includes sampling uncertainty in all 64 families and in the nested eight- and four-family step comparisons. [Full calibration](../results-next/n3-2b-calibration.csv)

The analysis used float64 dynamics, chunked control sums and extended-precision accumulation of paired population readouts. Full independent reductions on two billion-neuron families changed their paired coefficients by at most $7.69\times10^{-8}$. Of 456 rate–width–step endpoints, 26 reached the horizon $H=1027$, with maximum RMS $2.00\times10^{-13}$. The largest residual projection on a single rate was $4.78\times10^{-8}$ in coefficient units. The decision calculation widens the union of step-corrected sampling intervals on each side by 0.00001878 for measured step curvature, 0.00006293 for the conditional remaining endpoint evolution and 0.00000751 for arithmetic sensitivity. The latter uses the largest observed reduction change as a stress allowance across rates, widths and steps. The exact-flow continuation estimate uses the observed residual as input. [Arithmetic and stopping checks](n3-2b-execution.md) · [Continuation estimate and hypotheses](n3-endpoint-bound.md)

**Decision.** The expanded interval is **[1.304348, 1.305319]**. It covers 1.3047150202 and lies inside the original ±0.05% interval [1.304063, 1.305367]. The point estimate and prediction both round to 1.30 at three significant figures. Values in the upper part of the sensitivity interval round to 1.31. The agreed relative criterion passes, and Tier 1 Lean was authorized. The older 12-family discrepancy was principally sample fluctuation compounded by a smaller, independently resolved finite-width extrapolation bias. [Decision calculation](../results-next/n3-2b-gate.csv) · [Historical comparison](n3-historical-precision.md)
