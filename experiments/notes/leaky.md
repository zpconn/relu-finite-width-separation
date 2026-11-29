# LeakyReLU trajectories

The negative preactivation slope $\gamma$ takes values 0.1, 0.25 and 0.5. Every activation uses the same natural Gaussian families as the original ReLU experiment. The 7,632 pairs cover all six requested widths and use 200, 128 and 96 seeds per width on the three-, five- and seven-node grids.

## Flow and observables

Given a fixed training-node sign pattern, LeakyReLU multiplies each node projection by either one or $\gamma$. Its readout feature and hidden velocity are each linear functions of the neuron coordinates at fixed residual. The grouped Heun solver uses this property to evolve entire groups by one matrix. A stage-wise margin check certifies fixed signs, and near-boundary neurons receive direct updates. The derivative at exactly zero is $\gamma$. Both layers evolve for each hidden rate. The whole-circle endpoint mean is $(1-\gamma)\sum_j a_j\|w_j\|/(\pi\sqrt m)$. [Flow code](../relu_flow.cpp) · [Paired experiment](../leaky.py)

Each trajectory stops at a block endpoint with grid RMS at most $10^{-10}$, or at the original horizon $H$. If it reaches $H$ above tolerance, the driver records that endpoint and continues to interpolation tolerance. The `mean_H` field stores the early stopping proxy when the solver stops before $H$. Each raw row includes $X$, both finite empirical static predictions, the two trained endpoints, their scaled difference, and the centered slope-numerator control. The static predictions solve a separate $N\times N$ interpolation system at each training rate. [Variance reduction](inference.md)

The direct test compares all updated coordinates after 128 Heun steps and verifies the empirical static prediction against a dense Jacobian calculation. Each of the 18 tested trajectories crossed a gate. The largest coordinate discrepancy was $9.77\times10^{-15}$ and the largest static prediction difference was $7.77\times10^{-16}$. [Direct comparison](../leaky_check.py)

## Reproduction

From `experiments/` with NumPy, SciPy, and a C++17 compiler, run the following commands. The driver uses exclusive file creation for its raw output. Choose a fresh path when reproducing it.

Set `CIRCLE_PREDECESSOR` to the pinned checkout as in the [reproduction guide](../REPRODUCE.md#obtain-the-release-and-predecessor).

```sh
g++ -O3 -std=c++17 -shared -fPIC relu_flow.cpp -o /tmp/circle-leaky.so
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python leaky_check.py --library /tmp/circle-leaky.so
python leaky.py --library /tmp/circle-leaky.so --output /tmp/leaky.csv --workers 5
python leaky_summary.py --input /tmp/leaky.csv --predecessor-runs "$CIRCLE_PREDECESSOR/layer-rates/width-runs.csv" --output-dir /tmp
```

The inference script uses the centered control for the shortfall and the same through-origin denominator as the original sample. It bootstraps whole seed families 4,096 times across all widths. The test of amplitude proportionality uses the raw paired estimates in both experiments at $m=524288$, sharing the same resampled seed indices across activation and reference. Its contrast is $\sqrt m\,[S^{(\gamma)}_m-(1-\gamma)S^{(0)}_m]$. This tests the proposed proportionality at the largest observed width. An infinite-width ratio requires control of subleading terms. [Bootstrap calculations](../leaky_summary.py)

## Results

All 7,632 pairs reached the interpolation tolerance. Of the 15,264 single-copy trajectories, 576 continued beyond the predecessor horizon. Substituting the recorded horizon endpoints changed the fitted slope by at most $1.49\times10^{-7}$ across the 54 cells. [Raw endpoints](../results/leaky.csv) · [Cell estimates and intervals](../results/leaky-cells.csv)

In this table, each triple follows $\gamma=0.1,0.25,0.5$ from left to right. The last column estimates the root-width amplitude at the largest observed width. [Trend intervals](../results/leaky-trends.csv)

| $N$ | Six-width exponent | Final-interval exponent | $\sqrt{524288}\,S_{524288}$ |
| ---: | --- | --- | --- |
| 3 | .469, .470, .467 | .468, .478, .485 | 1.538, 1.467, 1.629 |
| 5 | .462, .466, .469 | .477, .487, .493 | 3.140, 2.689, 2.464 |
| 7 | .425, .433, .445 | .477, .487, .493 | 4.877, 4.202, 3.745 |

All nine final-interval 95% bootstrap intervals contain one half. At $\gamma=0.5$ the largest-width amplitude exceeds half the ReLU amplitude on all three grids. The paired excess is 0.822 [0.765, 0.876] at $N=3$, 0.655 [0.535, 0.771] at $N=5$, and 1.090 [0.863, 1.307] at $N=7$. The positive departures reject the proposed simple $(1-\gamma)$ amplitude law at the observed width. [Paired amplitude contrasts](../results/leaky-amplitude.csv)

The first three seeds of every cell were repeated with Heun step $1/8$. The largest absolute change in a scaled contrast across these seeds, grids and leaks was 0.00525 at width 512 and 0.0000161 at width 524,288. This sensitivity check covers 162 pairs. [Step-halving endpoints](../results/leaky-refinement.csv) · [Per-cell changes](../results/leaky-step-check.csv)

```sh
python leaky.py --library /tmp/circle-leaky.so --output /tmp/leaky-fine.csv --workers 4 --step .125 --limit-seeds 3
python leaky_refinement.py --main /tmp/leaky.csv --refined /tmp/leaky-fine.csv --output /tmp/leaky-step-check.csv
```
