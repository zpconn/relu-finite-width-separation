# Phase 1E · Step refinement and the apparent last-interval dip

The original six-width study reused a Gaussian prefix across widths. It measured a final local exponent of 0.4245 at $N=3$ and 0.4285 at $N=5$. Testing whether that interval differs from the preceding interval requires their covariance. Jointly resampling complete seed families from the archived raw data gives the following 95% percentile intervals for the **difference** (last minus previous).

| Grid | Estimate | 95% interval |
| --- | ---: | ---: |
| 3 | −0.06351 | [−0.16013, 0.03294] |
| 5 | −0.04160 | [−0.16803, 0.08254] |

Both intervals cover zero. Sharing seeds changes the joint sampling uncertainty. Each individual width has the same Gaussian marginal under shared and independent designs. Replication with independent widths tests whether the particular observed dip recurs. Even a precise dip across three widths would leave multiple candidate subleading functional forms.

A second estimator reduces static initialization noise using the same draws as the predecessor. Its motion term is the regression of $D_{static}-D$ on $X$. The companion static term uses the sign-conditioned, mean-zero control and analytical denominator from 1C. The two terms sum to the same population shortfall. This shifts the original final exponent upward to 0.4613 at $N=3$ and 0.4709 at $N=5$. The estimated dip shrinks to −0.0261 [−0.0870, 0.0343] and changes sign to +0.0109 [−0.0854, 0.1034], respectively. Sampling variation in static disorder contributed materially to the original apparent dip. [Controlled estimates](../refinement_legacy_controlled.csv)

## Independent replication

For each width $m=32768,131072,524288$, each seed initializes both full-network rates and all step sizes using the same Gaussian weights. The seed sequence is `[229731, seed, 1, m, 5]` with NumPy PCG64. This uses disjoint pseudorandom streams across widths and preserves pairing across steps. The design includes all 200 seeds per width for $N=3$ and 128 for $N=5$. The subset of seeds 0, 1 and 2 at all six grid/width combinations uses four additional equal Heun microsteps per finest step ($h=1/128$). The latter measures sensitivity of the selected discrete gradient at zero as the mesh shrinks. An error certificate valid across all exact Clarke solutions would require additional analysis.

The observable is the predecessor's through-origin slope of $N^2(Qf_{1/2}-Qf_2)$ on $1-Q_N f_0$. Training stops at each copy's first tested block boundary with RMS residual below $10^{-10}$ or at the predecessor's finite horizon. The CSV records the per-copy exact-flow continuation bound from the numerical endpoint up to that horizon. This bound concerns the remaining trajectory and does not control pre-stop discretization error.

At every step size the analysis reports the last two local exponents and their difference. It resamples seeds independently for each width, sharing bootstrap indices between all step sizes and the two rates at each width. The conditional static control from 1C is also computed on every independent-width initialization. The difference between results at 1/32 and 1/4 isolates step sensitivity on the very same draws. The maximum absolute change in the scaled contrast from 1/32 to 1/128 is descriptive for the three prespecified draws.

## Replication outcome

All 3,954 paired trajectories completed in 225.44 seconds on five workers. At the finest main step, the point estimates turned upward on both grids. Each interval below is a seed bootstrap percentile interval.

| Grid | Estimator | Previous exponent | Final exponent (95%) | Final minus previous (95%) |
| --- | --- | ---: | --- | --- |
| 3 | Raw | 0.3962 | 0.5301 [0.4427, 0.6187] | +0.1339 [−0.0173, 0.2813] |
| 5 | Raw | 0.4242 | 0.5380 [0.4408, 0.6360] | +0.1138 [−0.0553, 0.2778] |
| 3 | Static control | 0.4634 | 0.4825 [0.4286, 0.5378] | +0.0191 [−0.0802, 0.1205] |
| 5 | Static control | 0.4451 | 0.4873 [0.4136, 0.5648] | +0.0422 [−0.0934, 0.1833] |

Moving from $h=1/4$ to $1/32$ changes the raw final exponent by +0.000013 [−0.000675, 0.000715] and +0.000261 [−0.000701, 0.001231] on the two grids. These intervals exclude step effects comparable to the original 0.04–0.06 dip. Across the 18 additional microstepped pairs the largest absolute change in $D$ from 1/32 to 1/128 was 0.0000214. The largest scaled continuation bound in the main runs was $9.79 \times 10^{-8}$. [Raw estimates](../results/refinement-summary.csv) · [Controlled estimates](../results/refinement-controlled.csv) · [Per-pair records](../results/refinement-runs.csv)

The historical dip did not recur. Finite-sample variation is sufficient to account for the observed change of direction, and the independent cohort places a tight bound on the measured step-size sensitivity relative to the original dip. Both cohorts still allow a smaller population curvature that these three widths cannot identify.

## Reproduction

Run from the `experiments/` directory. The production CSV can be resumed by rerunning the same command after termination.

Set `CIRCLE_PREDECESSOR` to the pinned checkout as in the [reproduction guide](../REPRODUCE.md#obtain-the-release-and-predecessor).

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
g++ -O3 -std=c++17 -fPIC -shared relu_flow.cpp -o /tmp/circle_relu_flow.so
python refinement.py --library /tmp/circle_relu_flow.so --workers 5 --output results/refinement-runs.csv
python refinement_summary.py results/refinement-runs.csv results/refinement-summary.csv
python refinement_static.py results/refinement-static.csv
python refinement_summary.py results/refinement-runs.csv results/refinement-controlled.csv --static results/refinement-static.csv
python refinement_summary.py "$CIRCLE_PREDECESSOR/layer-rates/width-runs.csv" refinement_legacy_summary.csv --legacy
python refinement_summary.py "$CIRCLE_PREDECESSOR/layer-rates/width-runs.csv" refinement_legacy_controlled.csv --legacy --static results/1c/static.csv
```

The legacy analysis uses the predecessor's `width-runs.csv`, SHA-256 `94fc8b8b38da4870f58f848d8eaa2d6a8199f45fc8bc423f635367c11a2d92e7`. The default new design has 3,936 main paired trajectories and 18 microstepped pairs. A one-worker timing run at $N=5,m=524288$, independent seed 2000, took 3.29 seconds for all four main step sizes combined, with 90,376 KiB peak RSS. On this draw the scaled gap changed by 0.00002854 from 1/4 to 1/32. This out-of-design timing sample is excluded from the main estimates.
