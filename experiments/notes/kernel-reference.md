# Circle-kernel references for the activation sweep

For input directions separated by angle θ let ρ = cos θ. The population tangent kernel is
$K_τ(θ)=F(ρ)+τρ F'(ρ)$, where $F(ρ)=E[σ(X)σ(Y)]$ for jointly standard normal coordinates of correlation ρ. Gaussian integration by parts gives the derivative identity $F'(ρ)=E[σ'(X)σ'(Y)]$. The kernel uses independent standard-normal readouts. For either label vector in the study the grid target mean is one. The corresponding endpoint multiplier and paired slope are

$$b_{τ,N}=\frac{QK_τ}{Q_NK_τ},\qquad c_N=N^2(b_{1/2,N}-b_{2,N}).$$

Here $Q$ averages over a continuous rotation and $Q_N$ over the odd grid. Rotational symmetry gives identical entries in the population row and identical row sums in the training Gram. The reference follows directly by applying the Gram inverse to its constant eigenvector. The full matrix returned by `gram` has entries $K_τ(θ_{ij})$, with the factor $1/N$ for dynamics applied by the caller.

## Expressions used

Write $L=π-θ$ for $0≤θ≤π$. For ReLU, $F=(\sin θ + Lρ)/(2π)$, with $F'=L/(2π)$. For squared ReLU, $F=[3ρ\sin θ+L(1+2ρ^2)]/(2π)$ and its derivative is four times the ReLU feature covariance. These formulas integrate Gaussian radial moments and powers of cosine on the overlap between two active semicircles. They use the unit-Gaussian normalization, which gives $F(1)=1/2$ for ReLU and $3/2$ for squared ReLU. [Cho and Saul, 2009](https://proceedings.neurips.cc/paper/2009/file/5751ec3e9a4feab575962e78e006250d-Paper.pdf)

For LeakyReLU, $σ(z)=γ z+(1-γ)z_+$. The cross moment $E[X Y_+]=ρ/2$ gives $F_γ=γρ+(1-γ)^2 F_{\rm ReLU}$. The pure first harmonic integrates to zero on both the full circle and the grid. Both numerator and denominator of $b_{τ,N}$ acquire the same factor $(1-γ)^2$. All three leaky slopes therefore coincide exactly with the ReLU kernel baseline. Their finite-width flow biases can still differ.

For exact GELU, $σ(z)=zΦ(z)$. Set $T=1/4+\arcsin(ρ/2)/(2π)$ and $d=1/(2π\sqrt{4-ρ^2})$. Two Gaussian integrations by parts in $E[XYΦ(X)Φ(Y)]$ give $F=ρT+d$ and $F'=T+ρd(1+1/(4-ρ^2))$. Indeed $T=E[Φ(X)Φ(Y)]$ follows by subtracting two independent standard normals from $X,Y$ and integrating the resulting Gaussian over a quadrant. Also $d=E[φ(X)φ(Y)]$ and $2E[Xφ(X)Φ(Y)]=ρd$. These identities determine the second-derivative terms in integration by parts. The tabulated slopes use the rotation method below to preserve relative precision when the alias excess is small. The closed kernel supplies an independent check.

## Exact softplus integral and numerical evaluation

Write a Gaussian hidden vector as $(R\cos φ,R\sin φ)$, where $R$ has density $r\exp(-r^2/2)$ and $φ$ is uniform, independent of $R$. At fixed $r$ and grid offset $φ$, average the following three functions over the angles $v=φ+2πj/N$:

$$U=Q_N σ(r\cos v),\qquad B=Q_N σ'(r\cos v)\cos v,\qquad C=Q_N σ'(r\cos v)\sin v.$$

The last two coordinates represent the mean feature gradient in a frame aligned with the hidden weight. Averaging over offset, then over radius, gives the exact four scalar integrals

$$A=E_R[(E_φ U)^2],\quad H=E_R[(E_φ B)^2+(E_φ C)^2],\quad
a=E_R[\mathrm{Var}_φ U],\quad h=E_R[\mathrm{Var}_φ B+\mathrm{Var}_φ C].$$

Averaging the feature outer product on both axes gives $Q_N K_τ=A+a+τ(H+h)$, while $QK_τ=A+τH$. In particular

$$c_N=\frac{(3/2)N^2(Ah-Ha)}
{[A+a+(H+h)/2][A+a+2(H+h)]}.$$

This expression retains digits when $b_{1/2,N}$ and $b_{2,N}$ agree to several decimal places. The code integrates Rayleigh radii by Gauss–Legendre quadrature on $[0,12]$ and offsets with the periodic trapezoidal rule. For the requested softplus parameters, $|σ(r\cos v)|≤r+1$ and $|σ'|≤1$. Omitting the radial tail changes each second moment by less than $10^{-28}$, by integrating $2(r^2+1)r e^{-r^2/2}$ above 12. Successive angular and radial order doublings must agree in the four moments and in the scaled slope. The refinement difference estimates quadrature error. The independent checker splits at the cosine zeros, integrates each Softplus grid lag directly in polar coordinates with product Gauss–Legendre quadrature, and compares against the FFT-based Gram entry to absolute tolerance $5\cdot10^{-13}$.

## Population observable in the simulations

For radial mean $M(r)=Qσ(r\cos v)$, the off-grid output of a finite network is $m^{-1/2}\sum_j a_j M(\|w_j\|)$. ReLU gives $M=r/π$, LeakyReLU gives $(1-γ)r/π$, and squared ReLU gives $r^2/4$. For GELU, integration by parts in the angle gives $M=r^2e^{-x}[I_0(x)+I_1(x)]/(2\sqrt{2π})$ and $M'=re^{-x}I_0(x)/\sqrt{2π}$ with $x=r^2/4$. Softplus uses a cubic Hermite interpolant of the quarter-circle integrals for $M,M'$ at step $1/128$ in $βr$. The accompanying check evaluates independent adaptive angular quadratures for each activation at four radii.

Generate the [reference table](../kernel-reference.csv) and repeat the numerical checks from the `experiments/` directory with NumPy and SciPy installed.

```sh
OPENBLAS_NUM_THREADS=1 python3 kernel_reference.py
OPENBLAS_NUM_THREADS=1 python3 kernel-check.py
```

At $N=7$, exact GELU has $c_N=1.13851576\times10^{-6}$ and softplus with $β=2$ has $c_N=1.95885703\times10^{-6}$. The smallest eigenvalue of the normalized softplus training Gram at $τ=1/2$ gives a relaxation time of about 2900. The predecessor horizon spans only 2.92 times that relaxation time on this cell. A finite-time endpoint and its residual should be distinguished from interpolation when fitting these small differences.
