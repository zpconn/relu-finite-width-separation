# Experiment 1A · frozen training gates

The target, initialization, grid, two learning rates, through-origin regression and Heun step match the natural-seed width sweep in the predecessor's release. For every training node the sign mask is computed once from the initial hidden weights. Both the training output and its two parameter derivatives use that mask throughout the flow. The signed linear feature can become negative after the hidden vector crosses its initial hyperplane.

We record two population readouts of the same trajectory. With the original ReLU applied at prediction time, the exact mean is

$$Y_{\rm live} = \frac{1}{\pi\sqrt m}\sum_j a_j\|w_j\|.$$

With the initial hemisphere applied at all prediction points as well, the exact mean is

$$Y_{\rm fixed} = \frac{1}{\pi\sqrt m}\sum_j a_j w_j^\top\frac{w_j(0)}{\|w_j(0)\|}.$$

The frozen training features and both observation rules have the same tangent kernel at initialization. At zero initial radius, a probability-zero event, the code takes the hemisphere mean direction as zero.

## Grouping and verification

A sector with training mask M shares one time-dependent 3×3 linear map per Heun stage. Write v = (a, w₁, w₂) at initialization and T for its current map. The group's contribution to a training node uses the (0,1) and (0,2) entries of T (Σ vvᵀ) Tᵀ. Two additional second moments weighted by the components of the initial unit direction give the all-input frozen population mean. The live mean is evaluated neuron by neuron at the end. Stopping occurs at the predecessor's horizon or a grid RMS of 10⁻¹¹, whichever comes first. Dense finite-time comparisons cover both readouts, the initial deficit and the terminal RMS at all three grids and both rates. The first eight seed families additionally use step 1/8 at all widths.

## Reproduce

From the `experiments/` directory, run the following commands with NumPy installed. The final command also requires the original release's unmodified width-runs.csv in the specified checkout and the results of Experiment 1C.

Set `CIRCLE_PREDECESSOR` to the pinned checkout as in the [reproduction guide](../REPRODUCE.md#obtain-the-release-and-predecessor).

```sh
g++ -std=c++17 -O3 -fPIC -shared frozen/frozen.cpp -o frozen/libfrozen.so
OPENBLAS_NUM_THREADS=1 python frozen/validate.py
OPENBLAS_NUM_THREADS=1 python frozen/sweep.py
OPENBLAS_NUM_THREADS=1 python frozen/sweep.py --seeds 8 --step .125 --output results/frozen-refinement.csv
OPENBLAS_NUM_THREADS=1 python frozen/analyze.py --release "$CIRCLE_PREDECESSOR"
```

Each row of frozen.csv includes the seed, initial deficit X, the two final readouts and residuals. D denotes the paired contrast with all-input frozen gates and D_live uses the original population ReLU. Both include the factor N².

## Inference

Experiment 1C supplies the sign-conditioned and centered static shortfall score C. For each initialization let D₀ be the contrast of the empirical tangent-kernel interpolants and D be the contrast after frozen-gate training. The adjusted score is

$$[C + X(D_0-D)]/\mathbb E[X^2].$$

Its expectation equals the population slope shortfall. The denominator is the known population moment and is constant across seed draws at fixed N. The raw estimate uses the release's finite-sample ratio. The paired excess shortfall from restoring training gate changes uses the same seeds and widths in the original release.

We draw 4,096 seed-cluster bootstrap replicates with shared width indices at fixed grid size. For each grid the exponent fit minimizes the generalized least-squares residual for mS = B(m/512)^(1−α), using the covariance of the width vector mS from the bootstrap. B may have either sign. Searching α on [−1,3] with spacing 0.0025 preserves sign and includes noisy cells crossing zero. The interval uses the same precision matrix across replicates. The fit tests consistency with a single power on these six widths and does not establish an asymptotic expansion.

## Results and held-out check

At the original 200/128/96 seed counts, the signed raw shortfall at the largest width under all-input freezing is 0.000048, 0.000206 and −0.000151. The respective 95% bootstrap intervals all include zero. Switching the training gates from frozen to dynamic in the release increases the shortfall for each grid and every width. The variance-reduced decomposition shows why a signed total exponent can be hard to estimate. The static and dynamical contributions enter with opposing signs at N=3.

The supplementary quadratic control from Experiment 1C reduces uncertainty from static disorder further. It is centered in expectation at every width. Model comparisons use all six widths, GLS on mS with the cluster-bootstrap covariance, and a bootstrap lack-of-fit test. For each fitted null, recenter the cluster draws at the fitted six-vector, refit the nuisance parameters, and compare minimized weighted residual sums of squares. These approximate p-values describe fit over the sampled range. The tables report each model separately.

To check the small signed amplitudes, we drew disjoint seed blocks beginning at 1024, with 1024 seeds at N=3 and 256 each at N=5 and N=7. Each uses the original six nested widths. The two fit samples remain separate. Halving the step in the eight primary refinement families changes D at the largest width by at most 6.73×10⁻¹⁰ under global freezing and 2.95×10⁻⁹ with the live readout. The additional raw archive includes the empirical static contrast in column D and the individual frozen and live flow means.

| N | Original signed α, all inputs frozen | Held-out signed α, all inputs frozen | Held-out α, absolute dynamical score | Held-out signed α, live readout |
|---:|---:|---:|---:|---:|
| 3 | 1.275 [−1.00, 1.83] | unidentified [−1, 3] | 1.003 [0.983, 1.020] | 0.898 [0.883, 0.915] |
| 5 | 1.158 [0.950, 1.491] | 0.995 [−1.00, 1.373] | 1.033 [1.000, 1.063] | 0.915 [0.885, 0.945] |
| 7 | 0.955 [0.883, 1.025] | 0.948 [0.873, 1.010] | 1.045 [1.015, 1.075] | 0.920 [0.893, 0.950] |

The held-out N=7 total signed power fit has lack-of-fit p=0.0085. All three absolute dynamical fits have p≥0.24. Their quantity is E[|X(D₀−D)|]/E[X²], which bounds the magnitude of the signed dynamical bias. With all gates frozen, these measurements support inverse-width decay of the dynamical contribution, and Experiment 1C supplies a separately measured inverse-width static contribution. The experiment does not resolve a nonzero inverse-width asymptotic coefficient for the total signed shortfall at every grid. At N=3, conditional on the pure inverse-width model, the held-out prefactor is 0.0107 [−0.0214, 0.0416]. In a mixed fit S=A/m+B/√m the corresponding held-out B is 0.000011 [−0.000083, 0.000102]. For reference, the predecessor's live ReLU value of √m S at its largest width is 1.65.

Preserving the live ReLU population readout reverses the shortfall's sign over the sampled range. A constant mS is rejected at the empirical p-value floor of 1/4097 at all three grids in both blocks. Both an effective power and the alternative mS=A+B log(m/512) fit the held-out live data. For the logarithmic fit B is −4.63 [−5.36,−3.88], −12.69 [−17.29,−8.05] and −24.45 [−33.88,−15.17]. These fits have p=0.999, 0.586 and 0.676, respectively.

### Initial-radius localization

The held-out flow also records each neuron's exact contribution to the difference of live and frozen population means, a(||w||−w·w₀/||w₀||)/(π√m), partitioned by its initial radius. The ten bins span zero to 1/256, powers of two up to one, and all radii at least one. Their sum reconstructs the readout difference at each rate. Applying the paired contrast and population regression score preserves additivity. A single set of GLS logarithmic slope weights for the total live-minus-frozen correction is applied to every shell.

The contribution from r<1/8 to the fitted log slope is 113% [103%,127%], 130% [106%,179%] and 139% [113%,195%] in increasing grid order. The share can exceed 100% because larger radii contribute in the opposite direction. The probability that one Gaussian hidden vector falls within this radius is 1−exp(−1/128), about 0.78%. The localization implicates the nonuniform behavior of the population norm near the radial origin. A six-width grid does not distinguish an asymptotic logarithm from an effective power.

![Held-out frozen gate diagnostics](../results/frozen-diagnostics.png)

### Reproduce the additional block

Run these commands after generating the primary flow files and building the current frozen solver. The final plot uses Matplotlib.

```sh
OPENBLAS_NUM_THREADS=1 python static_ntk.py --quadratic
OPENBLAS_NUM_THREADS=1 python frozen/models.py
OPENBLAS_NUM_THREADS=1 python frozen/extra.py
OPENBLAS_NUM_THREADS=1 python frozen/extra_summary.py
python frozen/plot.py
```

The primary quadratic estimates and tests are in results/frozen-quadratic.csv and results/frozen-models.csv. Results named frozen-extra contain the independent replication. The three frozen-radial tables give the bin means, slopes and cumulative slope shares.

## Matched antisymmetric experiment

This second 1A study fixes the initial residual. Pairing each hidden vector with opposite readouts gives f₀=0 exactly and X=1. The estimand is the mean paired shortfall c−E[D]. We trained 256 mirrored seeds at both rates, all six widths and each of N=3,5,7 on the target 1+cos u. The first 24 draws match Experiment 1D exactly. Both empirical and population kernel endpoints match across the two solvers on those seeds. At the largest width halving the step for the first eight seeds changed the global-frozen paired D by at most 7.85×10⁻¹¹ and the live-readout D by at most 1.17×10⁻⁹.

| N | Global-frozen total exponent, 256 seeds | Frozen training, live readout total exponent, 256 seeds | Ordinary ReLU total exponent, 24 seeds |
|---:|---:|---:|---:|
| 3 | 0.999 [0.979, 1.015] | 0.893 [0.875, 0.910] | 0.464 [0.419, 0.504] |
| 5 | 1.010 [0.975, 1.038] | 0.906 [0.888, 0.925] | 0.481 [0.438, 0.514] |
| 7 | 1.004 [0.961, 1.036] | 0.908 [0.889, 0.927] | 0.464 [0.411, 0.501] |

These are six-width log regressions of absolute same-sign means, with seed families resampled jointly across widths. A bootstrap interval requires sign coherence in at least 97.5% of draws. The signed total shortfall is positive under global freezing and ordinary ReLU and negative under frozen training with a live readout.

| N | Global-frozen total at m=524,288 | Global-frozen dynamical term | Static term | Matched excess of ordinary ReLU over global freezing |
|---:|---:|---:|---:|---:|
| 3 | 1.091×10⁻⁶ | −8.289×10⁻⁸ | 1.174×10⁻⁶ | 0.001756 [0.001697, 0.001813] |
| 5 | 2.024×10⁻⁶ | 2.064×10⁻⁸ | 2.003×10⁻⁶ | 0.003269 [0.003152, 0.003389] |
| 7 | 3.470×10⁻⁶ | 3.495×10⁻⁸ | 3.435×10⁻⁶ | 0.004819 [0.004573, 0.005084] |

The global-frozen per-copy mean absolute dynamical shifts N²E|Yτ−Zτᵐ| have exponents between 0.997 and 1.028 across both rates and all grids. The paired absolute dynamical shifts have exponents 1.091, 1.374 and 1.346. Cancellation between the single-copy shifts affects the paired exponent. At the largest width, static disorder supplies most of the total signed global-frozen shortfall. The same calculation with the live readout gives total shortfalls of −0.0000797, −0.000223 and −0.000436.

The raw totals, the empirically subtracted dynamical shifts and the centered estimates appear in the per-width summary. For each rate, the centered estimate equals the measured Y−Z_static plus a controlled estimate of Z_static−Z_infinite. Let p=qK⁻¹, d=qₘ−pKₘ and ΔK=Kₘ−K. From the static shift we subtract the mean-zero first-order term dK⁻¹y and the centered quadratic term −dK⁻¹ΔK K⁻¹y−E[−dK⁻¹ΔK K⁻¹y]. The expectation uses m/2 independent pairs. Sectorwise Gaussian moments and finite Fourier integration give the deterministic recentering. The averaged dynamic, absolute dynamic and matched ReLU excess use the empirical endpoints directly and require no control.

```sh
export OPENBLAS_NUM_THREADS=1
python frozen/mirrored.py
python frozen/mirrored.py --seeds 8 --step .125 --output results/frozen-mirrored-refinement.csv
python frozen/mirror_control.py
python frozen/mirrored_summary.py
```

The final command also reads the existing 1D raw archive. [Per-copy raw endpoints](../results/frozen-mirrored.csv) · [Initialization controls](../results/frozen-mirrored-control.csv) · [Signed and absolute shifts](../results/frozen-mirrored-summary.csv) · [Exponent estimates and intervals](../results/frozen-mirrored-trends.csv)
