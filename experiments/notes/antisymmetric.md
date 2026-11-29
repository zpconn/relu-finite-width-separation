# Antisymmetric initialization and single-copy shifts

Experiment 1D trains five independent copies starting from exactly the same paired Gaussian parameters. Each odd grid has angles $2πj/N$. A seeded PCG64 stream with entropy (229731, seed, 0) supplies $m/2$ standard Gaussian triples. The second half reuses the hidden weights and negates the readouts. Consequently the two initial outputs $f_0$ and $Qf_0$ vanish identically. Each seed is shared across widths, grid sizes, rates and both targets. The 24 seed IDs reproduce the predecessor's antisymmetric control design at the two overlapping grid sizes and widths.

The implementation integrates the two-parameter-layer gradient flow with explicit trapezoidal (Heun) steps of size 1/4 and strict positive ReLU gates in each stage. A group of neurons with certified common gates admits an exact 3×3 parameter update for each stage. Every neuron sufficiently close to a face for the certificate to fail receives an individual update. Repartitioning retries a block when a group member might cross. The stopping threshold is training RMS below $10^{-10}$ at a block boundary or the predecessor's finite horizon $H_N$. The CSV retains training RMS, step count and horizon. Its tail bound applies to exact flow continued from the computed state through $H_N$. It does not bound time discretization or continuation beyond $H_N$.

## Endpoint observables

Let $K(x_i,x_l)$ denote the population ReLU NTK at hidden rate $τ$, without the grid-normalization factor $1/N$. Its population circle row is constant at $(2+τ)/π²$. Both targets have grid mean 1. Consequently the infinite-width endpoint for both targets is $Z_τ=((2+τ)/π²)/(N^{-1}\sum_l K(x_0,x_l))$. The network population mean $Y_τ=\sum_j a_j\lVert w_j\rVert/(π\sqrt m)$ is exact for the numerical endpoint. Each row gives $N²(Y_τ-Z_τ)$ for the requested single-copy comparison.

The static endpoint $Z_τ^{(m)}$ uses the same initial draw; we also record $N²(Y_τ-Z_τ^{(m)})$. Its readout features are $h_i=(w·x_i)_+$, gates $g_i=1_{w·x_i>0}$ and radius $R=\lVert w\rVert$. For each neuron its contributions to the unnormalized empirical NTK and population row are respectively $h_i h_l+τa²g_i g_l(x_i·x_l)$ and $(R h_i+τa²g_i(w·x_i)/R)/π$. Average these over the draw and right-solve the grid linear system against $y$. Mirrored copies contribute identical terms.

## Flips and sliding diagnostics

The solver classifies initial, intermediate and final signs with the same scalar dot product. Replacing the endpoint sign test with a BLAS dot can change the sign of a projection that rounds to zero. The unit of measurement is one neuron–node gate, with $mN$ gates in each run. The archive counts gates whose final sign differs from initialization, gates whose sign changes at least once between consecutive accepted states, and gates experiencing at least one change for which the two one-sided normal velocities at the start of the step point toward the hyperplane. The last count identifies discrete evidence for a sliding contact. Multiple contacts at the same face count once. Predictor-only excursions are omitted because the predictor is an internal stage, not an accepted state. On a step where additional gates also change, the inward test holds their start masks fixed. A numerical contact count requires a step-refinement check before an inference about the continuous inclusion.

## Reproduction

Run from the `experiments/` directory with Python, NumPy, SciPy and a C++17 compiler. The driver creates a new CSV and refuses to overwrite an existing raw archive.

```sh
g++ -std=c++17 -O3 -fPIC -shared relu_flow.cpp -o /tmp/circle_relu_flow.so
export OPENBLAS_NUM_THREADS=1
python antisymmetric_check.py --library /tmp/circle_relu_flow.so
python antisymmetric.py --library /tmp/circle_relu_flow.so --output results/1d/antisymmetric_runs.csv --workers 8
python antisymmetric_control.py results/1d/antisymmetric_control.csv
python antisymmetric_summary.py results/1d/antisymmetric_runs.csv results/1d
```

The independent NumPy Heun check exercises all three coordinates and both gate counters against ungrouped trajectories, including crossings under both targets. Eighteen cases with 512 neurons gave a maximum absolute coordinate error of $7.11×10^{-15}$ and identical counts (473 crossed and 143 inward faces in total). In a separate comparison all 192 slow and fast endpoints at the predecessor's 96 antisymmetric control pairs agreed at the precision of its archived CSV.

The cell summaries report Student intervals across independent seeds. Signed power-law fits use the absolute value of a same-sign mean at every fitted width. Widths are resampled jointly by seed to preserve the covariance. A fit with an observed sign change has no reported exponent. A bootstrap interval requires at least 97.5% of bootstrap draws to retain a common sign across widths. Pointwise intervals and descriptive exponent estimates are not simultaneous hypothesis tests.

## Results

The archive contains 8,640 endpoints. Of these, 186 reached the prescribed horizon before reaching the RMS threshold. The largest final training RMS was $3.33×10^{-7}$ at $N=15,m=512,τ=0.25$ on the constant target. The largest scaled continuation bound, $N²$ times the finite-horizon tail, was $3.70×10^{-6}$. For a typical largest-width cell, initialization disorder adds more noise than the dynamical signal. An unbiased per-seed control removes much of this noise. Define $p=q K^{-1}$ from the population kernel and subtract

$$L=N²(q_m-p K_m)K^{-1}y$$

from the scaled single-copy shift. Here $q_m,K_m$ are the empirical quantities at initialization and the residual starts at $-y$ for every seed. Linearity and $q=pK$ give $E[L]=0$ exactly, including for the empirical kernel built from mirrored pairs. The CSVs retain raw, controlled and empirical-kernel-subtracted estimates. [Control calculation](../antisymmetric_control.py) · [Per-seed controls](../results/1d/antisymmetric_control.csv)

The largest-width controlled estimates below use 24 shared seeds. The single-copy columns use $y=1+\cos u$. The final columns show pointwise 95% intervals for the two targets' paired shortfalls. [All rates and widths](../results/1d/antisymmetric_cells.csv) · [Raw trajectories](../results/1d/antisymmetric_runs.csv)

| $N$ | Slow shift | Fast shift | $S$, $1+\cos u$ | $S$, constant |
|---:|---:|---:|---:|---:|
|3|0.000568|0.002324|0.001756 [0.001694, 0.001818]|0.000943 [0.000923, 0.000963]|
|5|0.000986|0.004258|0.003272 [0.003142, 0.003401]|0.001043 [0.001013, 0.001073]|
|7|0.001420|0.006233|0.004813 [0.004536, 0.005089]|0.001101 [0.001064, 0.001137]|
|9|0.001940|0.008413|0.006472 [0.006122, 0.006822]|0.001098 [0.001066, 0.001129]|
|11|0.002350|0.010513|0.008164 [0.007674, 0.008653]|0.001134 [0.001107, 0.001162]|
|15|0.003222|0.014090|0.010868 [0.010093, 0.011644]|0.001115 [0.001082, 0.001148]|

At the three largest widths, the fitted paired exponents across grids span 0.447–0.526 for the cosine-plus-constant target and 0.494–0.540 for the constant target. Both single-copy shifts are positive at the largest width. Their three-width exponents span 0.400–0.524 at $τ=0.5$ and 0.437–0.526 at $τ=2$. These are finite-window estimates. [Exponent estimates and bootstrap intervals](../results/1d/antisymmetric_exponents.csv)

The dependence on $τ$ varies over the tested range. At the largest width, the fast shift exceeds four times the slow shift for $N≥5$ by 0.000314 to 0.001201, with positive pointwise intervals. The interval at $N=3$ includes zero. Increasing $τ$ from one to four gives less than fourfold growth for all tested $N$, with negative intervals for the analogous difference. A single superlinear-in-rate law across all five rates fails this diagnostic.

At $m=524288$, fitting $\sqrt m S_m=d_0+d_1N$ across $N=5,7,9,11,15$ gives $d_1=0.555$ [0.510, 0.600] for $1+\cos u$ and 0.00475 [0.00247, 0.00702] for the constant target. Each seed contributes a full vector of grid sizes to this estimate. The constant target retains a positive finite-width shortfall and shows markedly weaker grid-size dependence. Antisymmetric initialization changes both the sample law and the regression functional compared with the predecessor, so the natural-pair coefficient near 0.80 is a distinct comparison. [Grid-size regressions](../results/1d/antisymmetric_grid_scaling.csv)

## Contact refinement

At $m=8192$ and $τ=2$, eight shared seeds on each of the grids 3, 7, 15 and both targets give 48 matched trajectories at each of three step sizes. The total number of distinct inward-contact faces is 2,036 at $h=1/4$, 2,009 at $h=1/16$, and 2,096 at $h=1/64$. The corresponding ever-flipped counts are 6,662, 6,625, and 6,697. Relative to $h=1/64$, individual inward counts change by up to 14 faces at $h=1/4$ and 17 faces at $h=1/16$. The maximum change in the scaled single-copy endpoint falls from 0.000716 to 0.000182 over this refinement. These comparisons show that contacts are present at every resolution and that the identity and count of flagged faces remain step-sensitive. [Refinement runs](../results/1d/antisymmetric_contacts.csv)

```sh
python antisymmetric_contacts.py --library /tmp/circle_relu_flow.so --output results/1d/antisymmetric_contacts.csv
```

## Event-resolved sliding

A separate integrator follows the flow through $T=32$ at $τ=2$ on grids 3 and 5, widths 512 and 2048, both targets and seeds 0–7. A Heun step within a fixed region supplies a quadratic interpolant for the parameters. Its signed face projections are quadratic, so the first downward root locates a gate hit even when two crossings have the same endpoint signs. At an attracting face, the hidden velocity is projected onto the face tangent. This enforces zero normal velocity, equivalent to the convex gate selection that balances the two one-sided normal velocities. The time integral of the number of clamped faces accumulates on each interval. As the residual evolves, the solver releases a clamped face when one of its one-sided velocities changes sign. Along the quadratic interpolant the residual is quartic. The implementation checks the sign of the readout and both normal-force polynomials, using the Bernstein convex-hull bound to discard intervals without an exit. A competing event on the same neuron stops the numerical trajectory and is recorded in the archive. [Integrator](../antisymmetric_sliding.py) · [All attempted trajectories](../results/1d/antisymmetric_sliding.csv)

At each of $h=1/4,1/16,1/64$, the same 40 of the 64 designs completed. The other 24 reached competing faces at the origin, with hidden norms below $5×10^{-19}$. The calculations below condition on the 40 completed trajectories. Their 217,088 neuron–node faces include 865 distinct faces with positive-duration contact at each refinement, with 867 arrivals and 334 releases at the finest step. Total occupation times were 18,411.34, 18,406.45 and 18,406.15 face-time units, respectively. The finest-step time occupies 0.2650% of the available face-time. Each target and each grid–width combination has completed trajectories.

| $N$ | $m$ | Target | Completed of 8 | Mean distinct clamped faces | Mean clamped face-time | Mean occupation |
|---:|---:|---|---:|---:|---:|---:|
|3|512|constant|4|12.0|349.3|0.711%|
|3|512|$1+\cos$|5|12.2|352.5|0.717%|
|3|2048|constant|5|35.4|1048.7|0.533%|
|3|2048|$1+\cos$|6|32.3|958.6|0.488%|
|5|512|constant|4|16.0|157.6|0.192%|
|5|512|$1+\cos$|5|10.0|85.4|0.104%|
|5|2048|constant|5|33.2|449.3|0.137%|
|5|2048|$1+\cos$|6|17.5|157.9|0.048%|

Against the finest clamped endpoint, the mean absolute discrepancy in $N²Y(32)$ for ordinary Heun is 0.000481 at $h=1/4$, 0.0000912 at $h=1/16$ and 0.0000209 at $h=1/64$. The maxima are 0.00482, 0.000692 and 0.000133. The clamped integrator's own maximum discrepancy relative to its finest endpoint falls from 0.0000372 to 0.00000317 over the first two refinements. The event-resolved sample measures positive-duration contact under a specified sliding rule. A rule for continuing trajectories at the origin and an infinite-time analysis would be necessary to extend the check to every measurable solution.

One neuron at a single training node provides an independent analytic test. With initial parameters $(-1,1/4,1/2)$, unit rates and target one, the active evolution conserves $C=a²-w_x²$. Its hitting time is $\int_0^{1/4} [\sqrt{C+z²}(1+z\sqrt{C+z²})]^{-1}\,dz=0.2285068301$. On choosing the stationary gate at zero, occupation through time one is 0.7714931699. The test checks four successive step refinements, the occupation, the closed-form endpoint and interior polynomial exit roots. [Numerical check](../antisymmetric_sliding_check.py)

```sh
python antisymmetric_sliding_check.py
python antisymmetric_sliding.py --library /tmp/circle_relu_flow.so --output results/1d/antisymmetric_sliding.csv --workers 8 --seeds 8 --steps .25 .0625 .015625
```
