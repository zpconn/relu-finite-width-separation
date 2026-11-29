# Independent three-width test of curvature

Across 256 new seed families, the local logarithmic coefficients estimated at three consecutive width triples are **−3.74, −1.98 and −2.34**. Each pointwise 95% interval includes zero and the independently derived radial coefficient −2.9424. The full paired data give evidence of finite-width curvature when the three contrasts are tested jointly. A joint zero-contrast test gives $p=0.0098$, with a centered seed bootstrap giving $p=0.0074$. These data do not distinguish a logarithm from other corrections that bend the width curve over this range. [Design](n3-curvature-design.md) · [Contrasts and intervals](../results-next/n3-curvature-summary.csv) · [Joint result](../results-next/n3-curvature-joint.csv)

## Planned contrasts

The design fixed the cosine target, three-node grid, 256 independent seed families 1000–1255, widths $2^{15},2^{17},2^{19},2^{21},2^{23}$ and Heun step $1/128$. Within a seed family the mirrored initial pairs are shared across rates and nested across widths. At each width $F_s$ is the fast-minus-slow difference of the released variance-reduced coefficient estimates. This uses the original static and centered microscopic controls. Their matched finite-width expectations retain the estimator's signed network target. No limiting intercept is supplied to the curvature calculation. [Full measured trajectories](../results-next/n3-curvature-independent.csv)

For starting width $m$ and $\epsilon=1/\sqrt m$, compute seed by seed
$$
D_s=F_s(m)-3F_s(4m)+2F_s(16m),
\qquad L_s=-2D_s/(\epsilon\log 2).
$$
A constant and a term proportional to $\epsilon$ each cancel. If $F=\kappa+L\epsilon\log(1/\epsilon)+B\epsilon$ over the three widths, $\mathbb E L_s=L$. More generally $L_s$ measures the local curvature in those units. The predeclared estimands are the three mean $D$ and $L$ values. Each interval below uses the across-family standard error and the Student $t_{255}$ quantile. The CSV also provides three-comparison Bonferroni intervals.

| Starting width | Ending width | $D$ | Pointwise 95% interval | Local $L$ | Pointwise 95% interval |
|---:|---:|---:|---:|---:|---:|
| 32,768 | 524,288 | 0.007155 | [−0.002847, 0.017156] | −3.737 | [−8.961, 1.487] |
| 131,072 | 2,097,152 | 0.001900 | [−0.002697, 0.006496] | −1.984 | [−6.786, 2.817] |
| 524,288 | 8,388,608 | 0.001120 | [−0.000988, 0.003228] | −2.340 | [−6.744, 2.065] |

Adjacent triples overlap and their local coefficient estimates have correlations −0.556 and −0.447. Each pairwise difference of local coefficients has a 95% interval including zero. The first-to-last change is 1.40 [−5.43, 8.22]. Pointwise intervals do not capture this covariance. [Seed-paired comparisons](../results-next/n3-curvature-comparisons.csv)

The following joint summaries supplement the planned individual intervals. With the full three-dimensional seed covariance, Hotelling's $T^2=11.713$ gives $F(3,253)=3.874$ under the multivariate-normal reference. As a sensitivity check, 19,999 resamples of the complete centered seed vectors give $p=0.0074$ using the observed covariance in every draw. The equal-weight average of the three $L_s$ within each seed is −2.687 [−4.287, −1.087]. It measures an average across the three particular triples and requires no assumption that their local coefficients are equal. These tests assess the finite-width null of zero curvature across all three triples. The proposed physical coefficient and the infinite-width intercept were both excluded from the tests. [Analysis code](../n3_curvature.py)

## Stopping and physical step checks

The analysis requires exactly 5,120 distinct planned snapshots, checks the RMS against all three stored residuals, reconstructs the adjusted estimator, and verifies that every tight stop follows its primary stop. All 2,560 rate–width–seed trajectories reached both stops. Primary RMS was at most $9.60\times10^{-11}$, and tight RMS at most $1.00\times10^{-13}$. The main analysis uses tight stops. Tightening the stop changes mean $D$ by $1.42,2.83,5.65$ in units of $10^{-7}$ across the triples. Even the largest individual seedwise stop change across all triples is below $6.35\times10^{-7}$.

For physical time-step sensitivity, the independent matched step ladder used seeds 24–35. We filled its missing 32,768-neuron width at the same three steps to retain complete pairing on every triple. Halving $h=1/128$ to $1/256$ changed the three local $L$ means by −0.0167 [−0.0655, 0.0321], +0.0315 [−0.0322, 0.0951] and −0.0031 [−0.0602, 0.0541]. These observed changes are well below the primary sampling uncertainty. They bound plausible step variation at the measured resolutions, subject to the 12-family uncertainty. They do not give a certified error bound relative to exact continuous time. [Matched ladder](../results-next/n3_step_ladder.csv) · [Matched smallest-width extension](../results-next/n3-curvature-step-extension.csv)

To reproduce the analysis from the archived trajectories, run `python n3_curvature.py` from the `experiments/` directory. The two raw input cohorts use the existing three-node Heun solver.

~~~sh
export OPENBLAS_NUM_THREADS=1
g++ -O3 -std=c++17 -fPIC -shared n3_step_solver.cpp -o /tmp/n3-curvature-step.so
python n3_step.py --library /tmp/n3-curvature-step.so --output results-next/n3-curvature-independent.csv --widths 32768 131072 524288 2097152 8388608 --start-seed 1000 --seeds 256 --steps .0078125 --targets '1+cos'
python n3_step.py --library /tmp/n3-curvature-step.so --output results-next/n3-curvature-step-extension.csv --widths 32768 --steps .015625 .0078125 .00390625 --start-seed 24 --seeds 12 --targets '1+cos'
python n3_curvature.py
~~~

The raw solver creates new files and preserves existing archives. A fresh output directory can be supplied to the raw commands and to the analysis with its folder option, alongside the existing matched step ladder.
