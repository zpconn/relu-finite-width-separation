# Smooth and continuously differentiable activations

Experiment 1B trains the full finite network at both learning rates for Softplus with β = 2, 5, 20, exact GELU, and squared ReLU. Each row contains a matched pair. Grid sizes 3, 5 and 7 use the same PCG64 Gaussian prefix as the original circle study. The primary widths are 512, 2,048, 8,192, 32,768, 131,072 and 524,288. Seeds 0 and 1 form the pilot. Seeds 2–31 form an equally replicated extension. The large ensemble adds seeds ≥32 to reach 200, 128 and 96 families at N = 3, 5 and 7 respectively. The paired observations, initialization deficits, empirical linear interpolants, stopping times and residuals are archived with each run. The LeakyReLU runs use the piecewise-linear solver in `leaky.py`.

## Integration

We store θ = (a, w/√τ) and write J for the Jacobian of the grid outputs in these coordinates, including width normalization. The exact vector field is F(θ) = −Jᵀ(f − y)/N. At each step beginning at θ₀, set L = −J₀ᵀJ₀/N, d = θ − θ₀ and R(d) = F(θ₀ + d) − Ld. The equation d′ = Ld + R(d) holds for every d. Four explicit exponential Runge–Kutta stages evaluate the full nonlinear remainder. The eigendecomposition of the N × N matrix J₀J₀ᵀ/N suffices to apply all matrix functions of L on parameter space. Small scalar arguments use series for the φ functions. All parameter updates, reductions and eigensolves use binary64. [Cox and Matthews, *Exponential Time Differencing for Stiff Systems*](https://doi.org/10.1006/jcph.2002.6995)

The production schedule uses h(t) = (1+t)/4. It lands exactly on the predecessor horizon H if the residual RMS has not already fallen below 1e−10, then continues until this tolerance is reached. The population observable is the analytic or quadrature-evaluated radial activation mean. At initialization we solve the empirical Gram system separately for each rate. Comparing the two interpolants to the two nonlinear endpoints isolates motion of each empirical kernel. The inference script combines this difference with controlled estimates of the static intercept. [Population kernels](kernel-reference.md) · [Inference](inference.md)

For an endpoint that stopped before H, the corresponding `mean_H_*` and `rms_H_*` cells contain its early-stop estimates. For a run that reached H they contain the measured values at H. A small last residual defines a numerical interpolation criterion. The sensitivity studies below test the integration error separately.

## Endpoint checks

At N = 3, m = 512, seed 0, SciPy DOP853 integrated the full untransformed (a,w) equations to the production stopping time for each smooth activation and rate. The largest difference in N² times a single-copy mean was 3.53 × 10⁻⁷ over the Softplus and GELU cases and 1.88 × 10⁻⁵ for squared ReLU. [Independent integrations](../results/activation-flow-dop853.csv)

A second check used h(t) = (1+t)/16 at every activation and grid, for seed 0 at m = 512, 8,192 and 524,288. The largest differences in the paired D over the 15 comparisons per width were respectively 1.55 × 10⁻⁵, 4.12 × 10⁻⁷ and 2.57 × 10⁻⁹. Across 45 comparisons, the largest change relative to the same-seed nonlinear contribution |D − D_static| was 0.166%. These checks cover one initial draw. [Per-case refinement](../results/activation-flow-refinement-summary.csv)

Tightening the residual tolerance from 10⁻¹⁰ to 5 × 10⁻¹³ on two i.i.d. seeds at m = 524,288 changed D by at most 4.88 × 10⁻¹⁰ in the six GELU and Softplus β = 2 grid/activation combinations. For N ≥ 5 the maximum change was 1.58 × 10⁻¹². [Tolerance check](../results/activation-flow-tolerance-check.csv)

At N = 7, β = 2 and m = 512, the finite-horizon empirical regression slope was 1.43 × 10⁻⁵ below its interpolation value (96 seeds, pointwise 95% paired bootstrap interval for the difference [−2.55 × 10⁻⁵, −3.85 × 10⁻⁶]). The discrepancy exceeds the infinite-width slope $c_7=1.96\times10^{-6}$ for this activation. At m = 524,288 the estimated difference was −9.79 × 10⁻⁸ with interval [−4.64 × 10⁻⁷, 2.44 × 10⁻⁷]. The main slope analysis uses numerical interpolation endpoints. [Paired horizon slopes](../results/activation-flow-horizon-slopes.csv) · [Maximum individual discrepancies](../results/activation-flow-horizon-summary.csv)

The extended ensemble batches independent seed/rate copies through width 8,192 on the GPU and uses individual-copy reductions at larger widths. All batch members retain their own Jacobian, eigenvalues, initial conditions and stopping tests. Against the individual-copy implementation, D agreed to 2.94 × 10⁻¹³ over 36 small-width CPU checks and to 2.29 × 10⁻¹³ over four GPU checks at width 524,288. The largest empirical static contrast discrepancy in the latter checks was 4.14 × 10⁻¹². [CPU batch check](../results/activation-flow-batch-cpu-check.csv) · [GPU batch check](../results/activation-flow-batch-check.csv)

## Antisymmetric dynamics

The mirrored control duplicates each of m/2 Gaussian hidden vectors with opposite initial readouts. The flow checks X = 1 and the initial population mean vanishes up to floating-point reduction. Each paired-flow seed shares both copies’ parameters. The training motion D − D_static compares their scaled nonlinear contrast to the same initialization’s static empirical contrast. The table includes both its sign and its mean absolute value, along with each single-copy mean difference. Local residuals stop below 5 × 10⁻¹³. A separate column subtracts the remaining residual projected through the initial empirical kernel row from the observed endpoint. The fitted exponent here describes decay of mean absolute training motion. A seed-family bootstrap preserves its width covariance. [Mirrored flows](../results/activation-flow-mirrored.csv)

Across five smooth or continuously differentiable activations and three grids, the four-largest-width exponents for mean |D − D_static| range from 1.010 (GELU, N = 3) to 1.574 (Softplus β = 2, N = 7). The corresponding 95% seed-bootstrap intervals are [0.919, 1.069] and [1.460, 1.688]. With eight seeds these intervals are descriptive. In every cell the maximal absolute residual projection correction was below 1.6 × 10⁻⁵ of mean absolute motion. These finite-width fits quantify the suppression of pathwise matched motion under mirrored initialization. [Fits](../results/activation-flow-mirrored-fits.csv) · [Signed and absolute motions](../results/activation-flow-mirrored-summary.csv)

Four cells with imprecise signed totals in the eight-seed experiment were selected for replication. New seeds 8–95 repeat all six widths for Softplus β = 2 and 5 at N = 5 and GELU at N = 5 and 7. The selection uses the pilot. The replication uses disjoint seed IDs. [Held-out runs](../results/activation-flow-mirrored-holdout.csv)

At width 524,288 and held-out seed 8, fourfold time-step refinement changed the paired contrasts by 3.75 × 10⁻¹³ (Softplus 2 at N = 5), 2.66 × 10⁻¹¹ (Softplus 5 at N = 5), 8.97 × 10⁻¹³ (GELU at N = 5), and below floating-point resolution in the archived D for GELU at N = 7. [Held-out step check](../results/activation-flow-mirrored-refinement.csv)

## Gaussian sign reversal

For Softplus β = 2 an additional network receives the opposite of every original readout at initialization, with the same i.i.d. hidden vectors, width, learning rates and target. The forward and reversed runs have i.i.d. Gaussian marginals. Their output deficits add to two because their initial functions are negatives. Counting the two sign orientations as one seed family preserves their dependence in slope inference. The signed-score transfer analysis combines their training motions with a separately centered static score. [Reversed runs](../results/activation-flow-softplus2-readout-reversed.csv)

## Softplus crossover

For β = 20, all six primary widths exceed β² = 400. The auxiliary experiment adds m = 64, 128, 256 and 384 for all three grids and the same 32 paired-flow seeds. It adds seeds 32–255 at these widths and at 512 and 2,048. A static anchor uses the same 256 seeds across the six widths. The bootstrap resamples entire seed families, preserving cross-width, static/dynamic and slow/fast covariance. Local exponent intervals require positive shortfalls in both constituent cells. The records expose sign changes and uncertainty directly. [Extra flow runs](../results/activation-flow-crossover.csv)

The exponent between m = 64 and 256 rose from 0.625 to 0.930 on m = 512 to 2,048 at N = 3. The same comparison was 0.340 to 0.803 at N = 5 and 0.284 to 0.658 at N = 7. The pointwise 95% bootstrap intervals for the *change* were [−0.108, 0.701], [0.003, 1.021] and [−0.601, 1.285]. The estimates show faster decay above 400 in all three grids. The pointwise interval excludes zero only at N = 5. This two-window comparison leaves the location of a transition unresolved. [Crossover contrasts](../results/activation-flow-crossover-summary-comparison.csv)

## Reproduction

Run from the `experiments/` directory in an environment with NumPy, SciPy and PyTorch. The main archive used Python 3.12.3, NumPy 2.5.2, SciPy 1.18.1 and PyTorch 2.14.1+cu130 (CUDA 13.0 build) on an RTX 5090. The same entry point accepts `--device cpu`. Commands use fresh output paths.

```bash
export OPENBLAS_NUM_THREADS=1
python activation_flow.py --device cuda --seeds 2 --output results/activation-flow-smooth-pilot.csv
python activation_flow.py --device cuda --seeds 30 --start-seed 2 --output results/activation-flow-smooth.csv
python activation_flow_batch.py --batch 8 --output results/activation-flow-smooth-extension.csv
python activation_flow_batch.py --reverse-readout --activation softplus,2 --batch 8 --start-seed 0 --output results/activation-flow-softplus2-readout-reversed.csv
python activation_flow_batch.py --widths 512 8192 --activation gelu,0 softplus,2 relu2,0 --start-seed 0 --stop-seed 2 --device cpu --output results/activation-flow-batch-cpu-check.csv
python activation_flow_batch.py --widths 524288 --batch-through 524288 --grids 7 --activation softplus,2 gelu,0 --start-seed 0 --stop-seed 2 --output results/activation-flow-batch-check.csv
python activation_flow.py --mirrored --device cuda --tol 5e-13 --seeds 8 --output results/activation-flow-mirrored.csv
python activation_flow_mirror_summary.py
python activation_flow.py --mirrored --series softplus,2,5 softplus,5,5 gelu,0,5 gelu,0,7 --widths 524288 --start-seed 8 --step 0.0625 --growth 0.0625 --tol 5e-13 --device cuda --output results/activation-flow-mirrored-refinement.csv
python activation_flow_batch.py --mirrored --series softplus,2,5 softplus,5,5 gelu,0,5 gelu,0,7 --batch 8 --start-seed 8 --stop-seed 96 --output results/activation-flow-mirrored-holdout.csv
python activation_flow_check.py --pilot results/activation-flow-smooth-pilot.csv --output results/activation-flow-dop853.csv
python activation_flow.py --device cuda --widths 512 8192 524288 --step 0.0625 --growth 0.0625 --output results/activation-flow-step-refinement.csv
python activation_flow.py --activation softplus,2 gelu,0 --widths 524288 --seeds 2 --tol 5e-13 --device cuda --output results/activation-flow-tolerance-check.csv
python activation_flow_report.py --production results/activation-flow-smooth-pilot.csv results/activation-flow-smooth.csv results/activation-flow-smooth-extension.csv --refinement results/activation-flow-step-refinement.csv --output-dir results
python activation_flow.py --activation softplus,20 --widths 64 128 256 384 --seeds 32 --output results/activation-flow-crossover.csv
python activation_flow.py --activation softplus,20 --widths 64 128 256 384 512 2048 --start-seed 32 --seeds 224 --output results/activation-flow-crossover-extra.csv
python activation_flow_crossover.py anchor --output results/activation-flow-crossover-anchors.csv
python activation_flow_crossover.py summary results/activation-flow-crossover.csv results/activation-flow-crossover-extra.csv results/activation-flow-smooth-pilot.csv results/activation-flow-smooth.csv --anchor results/activation-flow-crossover-anchors.csv --output results/activation-flow-crossover-summary.csv
```
