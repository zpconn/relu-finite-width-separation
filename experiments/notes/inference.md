# Measuring a deterministic shift

For i.i.d. Gaussian initializations the estimand is the population through-origin regression slope, β = E[XD]/E[X²], where D = N²(Y₀.₅ − Y₂). Under antisymmetric initialization X = 1, so β is the mean of D. Results for one initialization law do not determine results for the other.

A width series with shared seed prefixes needs a seed-cluster bootstrap. In each bootstrap draw, use the same seed multiplicities for every width in the series and for both copies. Report signed shortfalls and intervals before fitting a log power law. When zero lies inside the uncertainty band, logging absolute values can manufacture an exponent. Report unresolved cells and their signed estimates. The interval-dip comparison is a difference of two adjacent local exponents sharing their middle point. Bootstrap the difference directly.

## A centered kernel control for i.i.d. slopes

For one neuron write Gⱼ for its unnormalized train Gram contribution and qⱼ for the corresponding population row. With K = E[Gⱼ], q = E[qⱼ] and p = qK⁻¹ = b 1ᵀ/N, the row dⱼ = qⱼ − pGⱼ has mean zero. Let f₋ⱼ omit neuron's j contribution from f₀ while retaining the normalization 1/√m. Write X₋ⱼ = 1 − Qₙf₋ⱼ. For each rate the following statistic has expectation zero by independence:

    Cτ = (1/m) Σⱼ X₋ⱼ dⱼ K⁻¹ (y − f₋ⱼ).

For D = N²(Y₀.₅ − Y₂), compute C = N²(C₀.₅ − C₂). The estimate of the shortfall is Σ[cX² − XD + C]/ΣX². Omitting j from both factors preserves centering even when f₀ and the empirical tangent kernel are dependent. The numerator has the same expectation as the raw numerator. The random finite-sample denominator can bias either ratio estimator. Resample the numerator and denominator together.

This control is the first variation of the frozen interpolant. It removes a source of sampling error in a test of an O(1/m) bias using seeds whose individual errors can be O(1/√m). Genuine training drift, including drifting ReLU gates, remains in the score. The centering argument applies to independent neurons and exact population kernel integrals. Quadrature accuracy must be checked against the scale of the claimed signal.

## Separating static disorder from motion

The primary activation analysis uses a more precise static anchor obtained by integrating out the readout signs and centering the quadratic empirical-kernel terms. The leave-one-out calculation above is independently available on 64 seed families. With $D_0$ the paired contrast from the exact empirical kernel and $c$ the population kernel slope, the population identity is

$$
S = \frac{\mathbb E[X(cX-D_0)]}{\mathbb E[X^2]}
       + \frac{\mathbb E[X(D_0-D)]}{\mathbb E[X^2]}.
$$

Both terms use the exact $\mathbb E[X^2]=1+Q_NQ_N'K_{\rm readout}$. The analysis resamples complete width families jointly and stratifies by membership in the static and dynamic samples to retain covariance on their overlap. The raw through-origin estimate is also recorded. The finite-horizon option uses both means at the predecessor's horizon. The interpolation option uses the residual-stopped endpoint. The underlying raw file records when the solver reached the residual threshold.

For power fits we allow signed amplitudes and minimize generalized least-squares error in $mS$. A profile fit that often reaches the exponent search bounds $[-1,3]$ is unresolved. We also fit $S=A/m+B/\sqrt m$ on each width window and retain a bootstrap interval for $B$. These two-term fits describe distinguishable amplitudes on the observed widths. They do not identify the remainder as $m\to\infty$. The mean absolute training contribution upper-bounds the magnitude of its signed mean. Its exponent is a separate measurement. [Inference code](../activation_inference.py) · [Static anchor construction](static-method.md)

The family fits allow one signed amplitude per grid and estimate a shared exponent for a single activation. They use inverse marginal bootstrap variances to weight cells. For uncertainty and lack of fit they jointly resample a seed across all three grids and every width, preserving its presence in the flow and static samples. The finite-horizon tables use the interpolation reference $c_N$ and the measured flow at $H_N$. The reported motion there is relative to the static interpolant, so it includes any unfinished training. [Family fit implementation](../activation_family.py) · [Endpoint definitions](activation_flow.md)
