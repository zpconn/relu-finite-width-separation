# Finite-width precision of the microscopic coefficient

**Independent calibration passed.** On 64 new Gaussian families through 2,147,483,648 neurons, the predeclared three-width extrapolation with free inverse-root and log amplitudes gives **1.304832 [1.304439, 1.305226]** after matched physical-step refinement. The wider numerical sensitivity interval **[1.304348, 1.305319]** includes 1.3047150202 and lies within the original ±0.05% band [1.304063, 1.305367]. The direct coefficient at the largest finite width is 1.304161 [1.304086, 1.304237]. Sampling fluctuation and finite-width curvature explain the original 12-family gap. This passes the agreed empirical criterion and unlocks Tier 1 Lean. The primary point and prediction both round to 1.30 at three significant figures. The sensitivity interval crosses the decimal rounding boundary at 1.305. [Independent gate and numerical allowances](../results-next/n3-2b-gate.csv) · [Historical contributions](../results-next/n3-historical-precision-decomposition.csv)

The subsequent study reruns the same 12 held-out families with resolved crossing and sliding events, tests the original extrapolation on independent families and measures curvature at additional widths. The event-corrected historical intercept is 1.301975 [1.300126, 1.303825]. An additional 512-family replication at the same widths separates a historical sampling deviation of −0.002179 from an ensemble extrapolation bias of −0.000561. The original physical step contributed +0.000232. The figures below document the original experiment. [Updated precision study](n3-calibration.md)

The largest 24-seed direct comparison uses $N=3$, $m=8{,}388{,}608$, and Heun $h=1/64$. For $1+\cos u$ the controlled estimate is 1.29847 [1.29715, 1.29979] against the microscopic coefficient 1.304715. Both round to 1.30 at three significant figures, but the finite-width discrepancy is resolved. For the constant target the estimate is 0.691817 [0.691456, 0.692178] against 0.693173. The experimental three-digit gate remains unverified. [Single-copy and paired comparisons](../results/boundary_transport_precision_summary.csv)

## Centering the per-neuron flux

Let $F_{i,\phi}$ be the scalar projected endpoint flux at oriented face $i,\phi$. With $M_-$ and $M_+$ the integrated off-face and on-face velocities and $\xi_\pm(\infty)$ the final coordinates on the two sign branches, the endpoint identity gives

$$F(\zeta)=\operatorname{sgn}(\zeta)M_{\mathbf1_{\zeta>0}}-\tfrac12(|\xi_+(\infty)|-|\xi_-(\infty)|).$$

$F$ vanishes outside a finite travel distance. Each member of the initial half-draw participates at each node, including near multiple faces. For $B=m/2$ independent Gaussian triples set $z_{ji}=w_j\cdot x_i$ and read the orientation $\phi$ from the sign of $w_j\cdot x_i^\perp$. Define the random coefficient-scale control

$$T=\frac{\sqrt m\,\tau b N}{2B}\sum_{j,i}a_j^2 F_{i,\phi}\left(\frac{\sqrt m\,z_{ji}}{\tau|a_j|}\right).$$

Conditionally on $a$, the orientation is independent of the standard Gaussian normal coordinate. Changing variables from $z$ to $\zeta$ in the expectation and integrating over $a$ gives an exact finite-width center

$$E T=\frac{\tau^2 bN}{2\pi}\sum_{i,\phi}\int F_{i,\phi}(\zeta)\left(1+\frac{\tau²\zeta²}{m}\right)^{-2}\,d\zeta.$$

The exponent $-2$ comes from integrating $|a|³$ against the Gaussian density with the additional normal-density factor. Subtracting $T-ET$ preserves the finite-network estimand for any accuracy of the boundary model. The control uses the immediate-release scalar rule consistently in both terms. Actual network endpoints use ordinary Heun and are evaluated independently of $F$.

The regressions also subtract a centered second-order static term. Partition the independent half-draw into disjoint blocks with fractions $\omega_j$. Write $d_j=\omega_j(q_j-pK_j)$, $e_j=\omega_j(K_j-K)K^{-1}y$. Each block quantity has zero expectation. Summing $-N²d_j K^{-1}e_k$ over $j\ne k$ has exactly zero expectation by independence. Together with the first-order static control, this reduces initialization variance without fitting a coefficient to the observed responses. [Full implementation](../boundary_transport_precision.py)

An independent test recomputed directed fluxes by integrating gate moments along physical time, checked the actual Gaussian-draw statistic including sign and orientation, and compared constant-target centering with its analytic value. For $L=1/(N\lambda_0)$ the constant-target flux is $(L-2|\zeta|)_+/4$; the exact finite-width center is $C_\tau\arctan(h)/h$ with $h=\tau L/(2\sqrt m)$. [Independent checks](../boundary_control_check.py)

## Width, sampling and discretization

At $m=2{,}097{,}152$, 12 shared seeds and $h=1/16$, adding the centered layer control reduces paired variance by factors of 81–212 across the six grid–target cells relative to the static controls alone. The mixed-target estimates on $N=3,5,7$ are 1.29555 ± 0.00373, 2.39655 ± 0.00827 and 3.57785 ± 0.01321, where the uncertainties are pointwise 95% half-widths. The corresponding predictions are 1.304715, 2.414513 and 3.606494. [Pilot trajectories](../results/boundary_transport_precision_pilot.csv)

| $N=3$, $h=1/64$ | $m=524288$ | $m=2097152$ | $m=8388608$ | Predicted limit |
|---|---:|---:|---:|---:|
| $1+\cos u$ |1.287193|1.294529|1.298467|1.304715|
| Constant |0.688549|0.690445|0.691817|0.693173|

Regressing the three paired estimates against $1/\sqrt m$ gives signed correction slopes −10.85 [−15.29, −6.41] for the mixed target and −3.10 [−4.85, −1.35] for the constant target. Each independent seed family supplies its own regression, preserving width covariance in the Student intervals. The mixed-target three-width intercept is 1.30214 [1.29961, 1.30466]. The two-largest-width intercept is 1.30241 [1.29979, 1.30502]. The latter covers the predicted coefficient and straddles the boundary between 1.30 and 1.31 when rounded to three significant figures. The constant-target two-largest-width intercept is 0.693189 [0.692415, 0.693963]. The linear extrapolation assumes the next correction is proportional to $1/\sqrt m$ on the coefficient scale. Its residual curvature test does not bound higher-order terms. [Refined runs](../results/boundary_transport_precision_refined.csv) · [Matched smaller-width runs](../results/boundary_transport_precision_refined_small.csv)

Reducing the step from $1/16$ to $1/64$ on the same first 12 seeds at $m=2{,}097{,}152$ lowers the mixed-target estimate by 0.000737 [0.000584, 0.000891]. The constant-target change is $1.45×10^{-7}$. Agreement of independent deterministic computations to many digits concerns the limiting scalar model; at these sizes both finite width and numerical integration affect the neural-network comparison.

Run the commands from the `experiments/` directory.

```sh
export OPENBLAS_NUM_THREADS=1
python boundary_transport_precision.py --library /tmp/circle_relu_flow.so --output results/boundary_transport_precision_pilot.csv --seeds 12 --workers 6 --widths 524288 2097152
python boundary_transport_precision.py --library /tmp/circle_relu_flow.so --output results/boundary_transport_precision_refined.csv --grids 3 --seeds 24 --workers 6 --widths 2097152 8388608 --step .015625
python boundary_transport_precision.py --library /tmp/circle_relu_flow.so --output results/boundary_transport_precision_refined_small.csv --grids 3 --seeds 24 --workers 2 --widths 524288 --step .015625
python boundary_transport_precision_summary.py
```

## Independent 32M-width holdout

The width law was fitted without the analytic coefficient, using 24 families from the three earlier widths. A new set of 12 families, seeds 24–35, was then simulated at widths 8,388,608 and 33,554,432. Six of the new families had an additional $h=1/256$ run at the smaller holdout width. The largest width uses $h=1/64$. [Prospective design](boundary_transport_holdout_design.md) · [Complete holdout analysis](../results/boundary_transport_holdout_analysis.csv)

| Target | Training forecast at 32M | Independent observation at 32M | Independent 8M/32M intercept (95% interval) | Proposed limit |
|---|---:|---:|---:|---:|
| $1+\cos u$ |1.300263|1.300684|1.302207 [1.300361, 1.304053]|1.304715|
| Constant |0.692230|0.692176|0.692833 [0.691706, 0.693959]|0.693173|

The independent observed-minus-forecast intervals are [−0.001800, 0.002643] and [−0.000762, 0.000654], respectively. Both include zero. Finite-width forecasting succeeds at this resolution. The held-out mixed-target intercept lies below the predicted coefficient at pointwise 95% confidence. The constant-target intercept covers the prediction and spans multiple third-digit values. Neither interval for relative discrepancy is contained in the prospective ±0.05% margin. Reducing $h$ from $1/64$ to $1/256$ at 8M shifts the mixed-target estimate by −0.0001992 [−0.0002261, −0.0001723] and the constant-target value by −0.000000372. [Holdout runs](../results/boundary_transport_precision_holdout.csv) · [Step refinement](../results/boundary_transport_precision_holdout_fine.csv)

At the observed holdout standard deviations, normal-approximation planning gives 77 mixed-target and 101 constant-target independent matched families for a 95% half-width of 0.05% of the proposed coefficient. A 32M four-copy benchmark used 68.5 seconds and 3.37 GiB peak RSS. Sampling cost also includes the matched 8M trajectories. At about 85 core-seconds per family, 101 matched families would take roughly 2.4 core-hours exclusive of refinement and contention. These numbers describe sampling half-width only. The mixed-target intercept itself is already 0.192% below the proposed value. Additional sampling at the same widths cannot control higher-order bias or remove time-step dependence. The design gives the separate uniform bound on the curvature in $m^{-1/2}$ that would be sufficient to control width extrapolation. [Conditional remainder and cost design](boundary_transport_holdout_design.md)

```sh
python boundary_transport_precision.py --library /tmp/circle_relu_flow.so --output results/boundary_transport_precision_holdout.csv --grids 3 --widths 8388608 33554432 --start-seed 24 --seeds 12 --workers 4 --step .015625
python boundary_transport_precision.py --library /tmp/circle_relu_flow.so --output results/boundary_transport_precision_holdout_fine.csv --grids 3 --widths 8388608 --start-seed 24 --seeds 6 --workers 2 --step .00390625
python boundary_transport_holdout.py
```

## Deterministic quadrature and independent validation

A weighted characteristic flow with kick $\epsilon$ and quadrature order independent of $m$ evolves a deterministic neuron distribution. The finite-network theorem uses concentration of random tube counts and, on the two resonant $N=3$ faces, a nondegenerate random residual difference to force departure from a face that becomes repelling. A reflection-symmetric Gaussian quadrature can preserve equality of the corresponding nodal residuals and allow continued pinning. Its coefficient therefore requires a separate joint quadrature/width argument that resolves the $O(\epsilon)$ tube and justifies the release rule. Deterministic integration over the entire $3m/2$-dimensional product Gaussian law of the original mirrored network would instead target the finite-width expectation itself. Independently scrambled product-law evaluations or direct held-out finite networks can test that expectation, with quantified time integration and sampling error. Inferring its limit to three digits also requires controlling the finite-width remainder. [Finite-network release argument](boundary-limit.md) · [Independent holdout](boundary_transport_holdout_design.md)
