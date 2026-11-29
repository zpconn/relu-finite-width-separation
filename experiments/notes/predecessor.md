# Reference experiment

The reference is the release `layer-rate-bias` at commit `5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895`. It contains the circle-grid kernel derivation, nonlinear flow tracking, frozen trajectory records and Lean certificates. The theoretical comparison in the predecessor uses a common deterministic horizon. Its observed finite-width exponents are fits to six widths. [Paper at the audited revision](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/paper/paper.md)

## Observable and seed design

For each draw of the initial network, write $X=1-Q_N f_0$, where $Q_N$ averages over the training grid. The population functional $Q$ averages over the entire circle. With $Y_\tau=Q f_\tau(H)$ and $D=N^2(Y_{1/2}-Y_2)$, the reported slope is $\sum X D/\sum X^2$. The natural sample uses independent Gaussian rows $(a,w_x,w_y)$ from PCG64 initialized with entropy `[229731, seed, 0]`. Width increases extend the same draw, and grid sizes reuse the same network. The hidden rates index the two copies of this network. The slow and fast readout rates are both one. The target is $1+\cos u$.

The static infinite-width predictions are $Z_\tau=Q f_0+b_{\tau,N} X$ with $c_N=N^2(b_{1/2,N}-b_{2,N})$. Put $U_\tau=Y_\tau-Z_\tau$. The population regression shortfall obeys the exact identity

$$S_m=N^2\,\frac{\mathbb E[X(U_2-U_{1/2})]}{\mathbb E[X^2]}.$$

For antisymmetric pairs, the same expression reduces to $N^2\mathbb E[U_2-U_{1/2}]$. Replacing the ordinary Gaussian experiment with a paired initialization changes its distribution as well as its estimator. Quantitative predictions for Table 5 must use the Gaussian regression functional.

## Reanalysis

The audit rebuilds the contrast from both endpoint means and computes $c_N$ from the constant mode of the angle kernel. It checks 3,216 rows, 30 through-origin slopes and shortfall intervals, 25 local exponents and intervals, and five pooled exponents and intervals against the release. Bootstrap percentile intervals use 4,096 draws, resampling seed families jointly across widths as in the paper. For a new diagnostic each replicate also differences the exponents on the final two width intervals. [Code](../predecessor_audit.py) · [Estimates](../predecessor_reference.csv)

| $N$ | Six-width exponent | $S_{524288}$ | $\sqrt{524288}\,S_{524288}/N$ | Final minus penultimate exponent (95% interval) |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 0.469 | 0.002280 | 0.550 | −0.064 [−0.160, 0.034] |
| 5 | 0.439 | 0.005117 | 0.741 | −0.042 [−0.168, 0.081] |
| 7 | 0.419 | 0.007457 | 0.771 | −0.058 [−0.178, 0.070] |
| 9 | 0.406 | 0.009832 | 0.791 | −0.074 [−0.232, 0.072] |
| 11 | 0.397 | 0.012133 | 0.799 | −0.109 [−0.295, 0.077] |

Each final decline lies within the uncertainty of that grid's paired-seed estimate. The five declines share random inputs. At large $m$, distinguishing a signed $1/m$ bias from the sample error of a root-width random fluctuation can require a larger sample or a centered control variate.

Run the audit with NumPy and an adjacent copy of the release.

Set `CIRCLE_PREDECESSOR` to the pinned checkout as in the [reproduction guide](../REPRODUCE.md#obtain-the-release-and-predecessor).

Run the commands from the `experiments/` directory.

```sh
OPENBLAS_NUM_THREADS=1 python predecessor_audit.py "$CIRCLE_PREDECESSOR"
```

## Timing and solver scope

The release reports 143.64 seconds on an Intel Core Ultra 9 285K with eight worker processes and single-threaded BLAS. The time covers simulation and writing the 3,216 Gaussian ReLU pairs. Compilation was timed separately. A common $3\times3$ parameter map evolves every neuron sharing a fixed gate pattern within a block. A margin bound certifies intervening gates at both Heun stages, and the solver evaluates neurons close to a boundary individually. A continuously varying activation gradient breaks the fixed-pattern map that delivers this speedup. [Implementation and original timing](https://github.com/zpconn/layer-rate-bias/tree/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/layer-rates)

On the current host, rerunning the unmodified grouped solver produced all 3,216 rows in **136.14 seconds**. The resulting CSV matched the release byte for byte (SHA-256 `94fc8b8b38da4870f58f848d8eaa2d6a8199f45fc8bc423f635367c11a2d92e7`). The run used GCC 13.3.0 with `-O3 -std=c++17 -shared -fPIC`, Python 3.12.3, NumPy 2.5.2, eight processes, and `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1`. GNU time recorded 1,037.24 user CPU seconds and 25.34 system CPU seconds. To replay, follow the release commands for `width_sweep.py --section width --workers 8` and compare the output with `layer-rates/width-runs.csv`.
