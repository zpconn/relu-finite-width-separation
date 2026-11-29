# Deterministic smooth-flow diagnostic

A near-zero paired shortfall could arise from opposing static and dynamical contributions or because the observable is insensitive to both. We compared the signs and sizes at N=3,5,7 for the smooth activations with particularly small signed effects. All nine deterministic dynamical contrasts have the same sign as their respective static coefficients.

The dynamical experiment integrates the full nonlinear equations on deterministic weighted Gaussian nodes. Each node represents a mirrored pair with a common initial hidden vector and opposite readouts. The width parameter m sets the kick ε=1/√m independently of the number of quadrature nodes. If qⱼ are branch masses summing to one, the output is ε⁻¹Σqⱼaⱼσ(wⱼ·x). Both parameter velocities retain the original factor ε. For each rate the comparison interpolant Z uses the initial Gram and population row of those same weighted nodes. This subtraction isolates training motion from finite quadrature error in the baseline.

| Activation | N | Fast minus slow dynamical term | Mirrored static prefactor | Sum |
|---|---:|---:|---:|---:|
| Softplus 2 | 3 | −0.000569 | −0.002883 | −0.003452 |
| Softplus 2 | 5 | −0.000916 | −0.001658 | −0.002574 |
| Softplus 2 | 7 | −0.000060 | −0.001987 | −0.002047 |
| Softplus 5 | 3 | 0.08161 | 0.03111 | 0.11272 |
| Softplus 5 | 5 | −0.01059 | −0.01429 | −0.02488 |
| Softplus 5 | 7 | −0.00609 | −0.04943 | −0.05553 |
| GELU | 3 | −0.15308 | −0.00946 | −0.16254 |
| GELU | 5 | −0.000916 | −0.001106 | −0.002022 |
| GELU | 7 | 0.000071 | 0.000068 | 0.000139 |

The dynamical column is mN²[(Y₂−Z₂)−(Y₀.₅−Z₀.₅)] at m=524,288. The static column is the second-order Gaussian moment coefficient for m times the mirrored ensemble's static shortfall. Their sum is a numerical comparison across interventions. The weighted flow omits the kernel and trajectory fluctuations of a finite random neuron ensemble. Passing from this flow to an asymptotic coefficient for that ensemble would require an error estimate for that replacement. Each sum is inside the corresponding pointwise interval from the first eight mirrored flow seeds using the quadratic static control. [Detailed comparisons, convergence and per-copy shifts](../results/smooth-quadrature-summary.csv) · [Static moments](../results/static-mirror-smooth-prefactors.csv)

Four cells also have an independent check using 88 held-out mirrored seeds. Three diagnostic sums are inside those pointwise intervals. For Softplus 5 at N=5 the diagnostic sum −0.02488 lies just above the held-out interval [−0.04131, −0.02543]. The finite-width ensemble and deterministic weighted flow need not agree exactly at this precision. [Held-out estimates](../results/static-mirror-smooth-holdout-cells.csv)

At N=7 both GELU single-copy dynamical terms are individually small (−0.0000078 and 0.0000632). At N=3, Softplus 2 illustrates a distinct cancellation within the dynamic term. The individual scaled shifts are 0.0128844 and 0.0123157, whose difference is −0.0005688. The paired static and dynamical contributions at that grid then add with the same sign.

## Numerical method and checks

We integrate in coordinates √qⱼ(θⱼ−θⱼ(0))/ε, with θ=(a,w/√τ). The resulting Jacobian consists of feature and derivative blocks weighted by √qⱼ. The existing exponential Runge–Kutta integrator advances the full nonlinear force. For stable paired outputs the solver cancels the two initial readouts analytically and evaluates [σ(z₊)−σ(z₋)]/ε using the actual rescaled preactivation displacements. Softplus uses a relative logarithm with expm1. GELU uses a central divided-difference expansion for arguments separated by less than 0.025. For population means we factor the difference of squared radii and integrate the radial derivative between the two radii by eight-point Gaussian quadrature. The scaled endpoint subtracts the initial readout projection of the small terminal grid residual. Each final uncorrected output, projection, grid RMS and static endpoint is in the raw tables.

The quadrature combines Gauss–Legendre integration on radial coordinates in [0,11] with the Gaussian radial density, equally spaced circle angles and Gauss–Hermite integration over readouts partitioned into mirrored pairs. The omitted radial probability is exp(−60.5). The coarse, medium and fine rules use respectively (14, 8N, 4), (22, 14N, 6) and (32, 24N, 8) radial, angle and signed readout nodes. Softplus 5 required two further refinements to (44, 44N, 8) and (52, 72N, 8). At N=3 its coarse width-131,072 contrast was 0.0251 while the finest two temporal-refined values were 0.08156176 and 0.08156147.

At m=131,072, halving the timestep schedule from (1+t)/4 to (1+t)/8 changes the nine fine-rule paired terms by at most 0.000038. Increasing the width parameter fourfold with the same integration and quadrature settings changes the estimates by at most 0.000044. A separate direct DOP853 integration on the coarse nodes at m=8,192, N=3, τ=2 and t=64 agrees with the numerical population readout within 2.8×10⁻¹² across the three activations. It forms the output directly from both signed populations and evolves physical neuron coordinates. [Independent check](smooth_quad_check.py)

## Reproduction

The commands use Python, NumPy, SciPy and PyTorch. The final summary also uses the repository's mirrored static moment and empirical tables.

```sh
export OPENBLAS_NUM_THREADS=1
python frozen/smooth_quad_check.py
python frozen/smooth_quadrature.py --rules coarse --output results/smooth-quadrature-coarse.csv
python frozen/smooth_quadrature.py --rules medium --output results/smooth-quadrature-medium.csv
python frozen/smooth_quadrature.py --rules fine --widths 131072 --output results/smooth-quadrature-fine.csv
python frozen/smooth_quadrature.py --rules fine --widths 131072 --step .125 --output results/smooth-quadrature-refined.csv
python frozen/smooth_quadrature.py --rules higher highest --activation softplus,5 --widths 131072 --step .125 --output results/smooth-quadrature-sharper.csv
python frozen/smooth_quadrature.py --rules fine --activation softplus,2 gelu,0 --widths 524288 --step .125 --output results/smooth-quadrature-largest.csv
python frozen/smooth_quadrature.py --rules higher --activation softplus,5 --widths 524288 --step .125 --output results/smooth-quadrature-largest5.csv
python frozen/smooth_quad_summary.py
```
