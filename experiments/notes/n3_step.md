# Three-node calibration under matched physical step halving

The mixed-target Heun correction moves the held-out two-width intercept farther below the microscopic prediction. At steps $1/64$, $1/128$ and $1/256$, the 8M/32M intercepts are 1.302206, 1.302092 and 1.302034. The pointwise 95% interval for the finest value is [1.300184, 1.303885]. Linear extrapolation in step size from the last two levels gives 1.301977 [1.300126, 1.303828]. Its change from $h=1/64$ is −0.000229 [−0.000272, −0.000185], whereas closure of the original gap to 1.304715 would require an upward shift of approximately 0.00251. Tightening the training RMS threshold from $10^{-10}$ to $10^{-13}$ changes the original mixed-target $h=1/64$ intercept by −0.00000123. The finite-width extrapolation remains conditional on the width dependence of the correction. [Design](n3_step_design.md) · [Cell and intercept estimates](../results-next/n3_step_summary.csv)

## Matched measurements

Each width, target and physical step reuses the same 12 mirrored Gaussian seed families, IDs 24–35. The two learning rates start from the same initial weights. We use $C_m=\sqrt m\,9[(Y_2-Z_2)-(Y_{1/2}-Z_{1/2})]$ and the released exactly centered controls to lower sampling variance. Those controls cancel identically in within-seed step changes. Each trajectory was sampled at two stopping thresholds. The largest primary and tightened RMS values were $9.68\times10^{-11}$ and $9.96\times10^{-14}$. The reported step comparison uses the tightened states and subtracts $b\,Q_N(f-y)$, the linear prediction for residual contamination. Raw population means, all three terminal residuals and the unadjusted time snapshots are recorded independently.

| Width | $C_{1/128}-C_{1/64}$ | $C_{1/256}-C_{1/128}$ | Linear-in-$h$ correction relative to $1/64$ |
|---:|---:|---:|---:|
|131,072|−0.0000991|−0.0000542|−0.0002076|
|524,288|−0.0001560|−0.0000461|−0.0002482|
|2,097,152|−0.0001176|−0.0000571|−0.0002318|
|8,388,608|−0.0001354|−0.0000619|−0.0002591|
|33,554,432|−0.0001247|−0.0000596|−0.0002439|
|Matched two-width intercept|−0.0001140|−0.0000573|−0.0002286|

The two-width intercept is computed independently for each seed as twice its largest-width observation minus its 8,388,608-width observation. The ratio of the mixed-target intercept increments is 0.503 with matched-seed bootstrap interval [0.323, 0.765]. This supports a first-order time correction over the measured range. The constant target has a last-two-level extrapolated intercept of 0.692831 and a step correction of $7.75\times10^{-10}$ relative to $1/64$. It serves as a check on integrator sensitivity at fixed initialization and width. [Per-snapshot observations](../results-next/n3_step_ladder.csv) · [Increment ratios](../results-next/n3_step_ratios.csv)

## Certified global groups

The solver reads the $m/2$ independent parameter triples. For every mirrored pair with initial normalized margin larger than $24/\sqrt m$, its mask and $3\times3$ outer-product sum are stored in a global group. For smaller margins, both members enter the released adaptive near-face solver. At a block boundary each global group has cumulative map $T$ and covariance $T S_0 T^T$. At a trial or accepted stage with block-relative map $M$ the original normalized margin $d$ remains valid if
$$\|(M-I)_{\rm hidden}\|_F\|T\|_F+\|(T-I)_{\rm hidden}\|_F<d.$$
This suffices because every original parameter vector's normalized projected displacement is bounded by the left-hand side. Each stage calls the released Heun derivative and tests the corresponding group margin; the accepted block endpoint has a further check. Uncertified near groups are retried after repartitioning. A failed global certificate triggers a restart with a wider explicitly represented band. Global and near groups both contribute the actual current residual. No population force or finite-width approximation replaces the network gradients.

At a snapshot, the final parameters of each global pair are recovered from its cumulative map. To avoid cancellation in $Qf$, the pair sum $a_+\|w_+\|+a_-\|w_-\|$ uses the paired mean and difference and the rationalized difference of norms. The terminal circle integral for a single ReLU neuron remains $a\|w\|/(\pi\sqrt m)$. The direct coordinate comparison across 12 controlled designs gave maximum parameter error $2.67\times10^{-15}$ and maximum population-mean difference $6.78\times10^{-15}$. A second check matches 132 actual endpoints with archived and independently rerun released-solver trajectories. The largest population-mean difference is $1.17\times10^{-13}$ and the largest discrepancy in adjusted coefficient units is $6.05\times10^{-9}$. [Coordinate and shell checks](../results-next/n3_step_check.csv) · [Endpoint replay](../results-next/n3_step_replay.csv)

Every snapshot also decomposes the trained population mean into its part tangent to the initial radius and its radial curvature term
$$Y_{\rm radial}=\frac{1}{\pi\sqrt m}\sum_j a_j\big(\|w_j\|-w_j\cdot\widehat w_{j,0}\big).$$
For a positive projection $p=w_j\cdot\widehat w_{j,0}$, compute the difference as $w_{\perp}^2/(\|w_j\|+p)$; for a negative projection, use the direct difference. Twelve signed shell sums partition initial radii at the powers of two from $2^{-9}$ through $2^1$, with underflow and overflow bins. The shell values are **unscaled** single-copy population means. Multiply their fast-minus-slow difference by $9\sqrt m$ for comparison with the coefficient.

## Reproduction

The main ladder took 190 s with four workers on the study machine. A single 32M-width mixed fast copy at $h=1/256$ took 4.93 s on the benchmark; peak memory was 519 MiB for the single-worker integration benchmark.

Run the commands from the `experiments/` directory.

```sh
export OPENBLAS_NUM_THREADS=1
g++ -std=c++17 -O3 -fPIC -shared n3_step_solver.cpp -o /tmp/n3_step_fast.so
g++ -std=c++17 -O3 -fPIC -shared relu_flow.cpp -o /tmp/n3_step_reference.so
python n3_step_check.py --library /tmp/n3_step_fast.so --reference /tmp/n3_step_reference.so --output results-next/n3_step_check.csv
python boundary_transport_precision.py --library /tmp/n3_step_reference.so --output results-next/n3_step_reference.csv --grids 3 --widths 131072 --start-seed 24 --seeds 3 --workers 2 --step .00390625
python n3_step.py --library /tmp/n3_step_fast.so --output results-next/n3_step_ladder.csv --workers 4
python n3_step_summary.py
python n3_step.py --library /tmp/n3_step_fast.so --output results-next/n3_step_substeps.csv --widths 8388608 33554432 --start-seed 24 --seeds 3 --workers 2 --steps .001953125 .0009765625 --targets '1+cos'
```

## Physical microsteps on both top widths

For seeds 24–26, each $1/256$ interval was further subdivided into two and four complete Heun steps. Moving from $1/64$ to $1/1024$ shifts the matched two-width mixed intercept by −0.000220 [−0.000324, −0.000115]. The observed $1/1024$ intercept differs from the forecast based on $1/128$ and $1/256$ by −0.0000081 [−0.0000590, 0.0000429]. The $1/512$ and $1/1024$ levels alone imply a linear-in-step correction of −0.000235 relative to $1/64$. These independent gradient evaluations at finer substeps preserve the sign and small magnitude of the measured effect. [Microstep endpoints](../results-next/n3_step_substeps.csv) · [Matched comparisons](../results-next/n3_step_substep_summary.csv)

```sh
python n3_step_substep_summary.py
```
