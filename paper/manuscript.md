# Moving ReLU Gates Break the $O(1/m)$ Finite-Width Bias Law: A Machine-Checked Separation

**Author** Zach Conn

**Abstract.** Perturbative finite-width expansions around the Neural Tangent Kernel (NTK) predict $O(1/m)$ signed corrections under mirrored initialization. We establish a machine-checked mathematical separation proving that this $O(1/m)$ law breaks down at leading order to $\Theta(m^{-1/2})$ for ReLU networks strictly because activation boundaries move. Comparing two shared-seed, bias-free two-layer networks trained on any fixed odd $N$-point circle grid ($N\ge3$) with hidden-layer learning rates $\tau\in\{1/2,2\}$ against their infinite-width NTK contrast, we prove three theorems in Lean 4: (1) smooth $C^3$ activations with bounded first three derivatives and positive-definite population Grams obey an $O(1/m)$ signed bias over exponentially long windows and on a high-probability interpolating event—with a bounded $C^\infty$ counterexample showing infinite-time conditioning is necessary—whereas globally frozen-gate ReLU obeys $|S_m(\infty)|\le C/m$ unconditionally; (2) live moving-gate ReLU obeys $\sqrt{m}\,S_m(\infty)\to\kappa_{\mathrm{mir}}^h(N)>0$ for every measurable selection of global Clarke flows on both $y_j=1$ and $y_j=1+\cos(2\pi j/N)$; and (3) although both targets share the same infinite-width NTK contrast, moving gates separate their large-grid scalings to $\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)/N\to L_{\mathrm{mix}}\approx0.5393$ versus $\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)\to 21\pi^3/800\approx0.8139$, with the constant-target bias driven exclusively by Filippov sliding ($D_1=0$, $D_2<0$ a.e.). On $N=3$, a prespecified extrapolation from networks up to $2^{31}$ neurons gives $1.304832$, matching the face-integral value $1.304715$.

## Introduction

In the infinite-width Neural Tangent Kernel (NTK) limit [@jacot2018], gradient flow on squared loss reduces to lazy training around the initial linearization [@chizat2019]. Systematic finite-width expansions—including the neural tangent hierarchy [@huang2020], Feynman-diagrammatic asymptotics [@dyer2020], and effective field theories of wide networks [@roberts2022]—treat finite-width corrections as analytic series in inverse width $1/m$. Antisymmetrical (mirrored) initialization [@zhang2020] eliminates the $O(1)$ initial-output fluctuation and cancels first-order kernel drift, so smooth activations obey an $O(1/m)$ signed bias law.

Earlier work introduced a paired hidden-layer learning-rate experiment on the unit circle, comparing two networks initialized from the same weights and trained at hidden rates $\tau=1/2$ and $\tau=2$ against the infinite-width tangent-kernel contrast [@conn2026]. Here we establish a machine-checked mathematical separation on every fixed odd circle grid of size $N\ge3$: smooth $C^3$ activations with bounded derivatives and globally frozen-gate ReLU both obey $O(1/m)$ signed bias laws (with a bounded $C^\infty$ counterexample showing infinite-time conditioning is sharp for smooth networks), whereas live moving-gate ReLU breaks $O(1/m)$ unconditionally to a strictly positive $\Theta(m^{-1/2})$ endpoint bias across every measurable selection of global Clarke flows, with distinct large-grid scalings $\Theta(N/\sqrt m)$ versus $\Theta(1/\sqrt m)$ driven on the constant target exclusively by Filippov sliding. All mathematical statements and proofs are verified in Lean 4 and Mathlib [@demoura2021; @mathlib2020]; empirical calibrations up to $2^{31}$ neurons appear in Section 6, and a complete declaration-by-declaration audit appears in Appendix B ([statement audit](statement-audit.md)).

## Setup and main results

::: {#def-experiment .definition title="Circle grid, mirrored Gaussian initialization, and paired flows"}
For an integer $N\ge3$, write $x(u)=(\cos u,\sin u)$ and $x_j=x(u_j)$ at $u_j=2\pi j/N$ ($0\le j<N$). Define the circular and grid averages
$$
Qh=\frac{1}{2\pi}\int_0^{2\pi} h(x(u))\,du,
\qquad Q_N h=\frac{1}{N}\sum_{j=0}^{N-1}h(x_j),
$$
using the same notation $Q_N y=N^{-1}\sum_{j=0}^{N-1}y_j$ for label vectors $y\in\mathbb R^N$. For width $m=2L$ and activation $\sigma$, a bias-free two-layer network with parameters $\theta=(a_k,w_k)_{k=1}^m\in(\mathbb R\times\mathbb R^2)^m$ has output, training residual, and empirical loss
$$
f_\theta(x)=\frac{1}{\sqrt m}\sum_{k=1}^m a_k\sigma(w_k\cdot x),
\qquad r_j(\theta)=f_\theta(x_j)-y_j,
\qquad \mathcal L(\theta)=\frac{1}{2N}\sum_{j=0}^{N-1}r_j(\theta)^2.
$$
Under *mirrored Gaussian initialization* [@zhang2020], draw $L$ independent triples $z_j=(a_j,w_j)\sim\mathcal N(0,I_3)$ and pair each with $(-a_j,w_j)$ so that $f_{\theta(0)}\equiv 0$ and $r(0)=-y$. Given a hidden learning-rate ratio $\tau\in\{1/2,2\}$ and readout rate $1$, both training copies start from the same mirrored draw $\theta(0)$ and evolve according to one of three models:

1. *Smooth model:* $\sigma\in C^3(\mathbb R)$ and $\dot a_k=-\partial_{a_k}\mathcal L(\theta)$, $\dot w_k=-\tau\nabla_{w_k}\mathcal L(\theta)$ for all $t\ge0$.
2. *Globally frozen ReLU model:* at every training and query input $x\in S^1$, the $k$th feature is replaced by $\mathbf 1_{\{w_k(0)\cdot x>0\}}\,w_k(t)\cdot x$, with both $a_k$ and $w_k$ trained by the resulting smooth ODE.
3. *Live (moving-gate) ReLU model:* $\sigma(s)=[s]_+=\max(s,0)$, and $\theta:[0,\infty)\to(\mathbb R\times\mathbb R^2)^m$ is coordinatewise absolutely continuous on every compact interval $[0,T]$ with velocity lying almost everywhere in the closed convex hull of essential limiting values of the weighted negative loss gradient [@clarke1990, chap. 2]. A *measurable selection* assigns each seed $z\in(\mathbb R\times\mathbb R^2)^L$ a global solution pair $(\theta_{1/2},\theta_2)$ with $z\mapsto\theta_\tau(t)$ measurable for every $t\ge0$ (allowing arbitrary dependence on $z$ and $\tau$). [Grid and mirrored network](../formal/MirrorParity.lean#L40-L77) · [Gaussian law](../formal/SmoothCoercivity.lean#L19-L20) · [Clarke selections](../formal/ReLUClarkeExperiment.lean#L20-L34)
:::

::: {#def-observable .definition title="Paired slope, population NTK reference, and signed shortfall"}
For a shared-seed pair $(\theta_{1/2},\theta_2)$ of width $m=2L$, let $Y_{\tau,m}(t)=Qf_{\theta_\tau(t)}$ and $Y_{\tau,m}(\infty)=\lim_{t\to\infty}Y_{\tau,m}(t)$ when the limit exists. Define the signed two-rate contrast, its Gaussian mean, and the signed shortfall by
$$
D_m(t)=N^2\big(Y_{1/2,m}(t)-Y_{2,m}(t)\big),
\quad s_m(t)=\mathbb E[D_m(t)],
\quad S_m(t)=c_N(t)-s_m(t),
$$
and for any measurable event $G$ of positive probability set $s_{m\mid G}(\infty)=\Pr(G)^{-1}\,\mathbb E[D_m(\infty)\mathbf 1_G]$. Here $c_N(t)$ is the same slow-minus-fast contrast for the population-NTK linear flow $\dot r^*=-A^* r^*$, $r^*(0)=-y$ [@jacot2018], where $k_\tau$ is the initialization-averaged tangent kernel, $A^*_{ij}=k_\tau(x_i,x_j)/N$, $\lambda_{0,N}(\tau)$ is the eigenvalue of $A^*$ on the constant grid vector, and $k_0(\tau)=Q[k_\tau(\cdot,x_0)]$. When $Q_Ny=1$ and $A^*$ is positive definite, rotational invariance gives
$$
c_N(t)=N^2\Big(b_{1/2,N}\big(1-e^{-\lambda_{0,N}(1/2)t}\big)-b_{2,N}\big(1-e^{-\lambda_{0,N}(2)t}\big)\Big),
\quad b_{\tau,N}=\frac{k_0(\tau)}{\lambda_{0,N}(\tau)},
$$
with infinite-time benchmark $c_N(\infty)=N^2(b_{1/2,N}-b_{2,N})$. [Paired observable](../formal/SmoothBias.lean#L28-L64) · [Population slope](../formal/SmoothPopulationSlope.lean#L208-L295) · [Shortfall identity](../formal/HeadlineSmooth.lean#L62-L76)
:::

::: {#def-face-coeff .definition title="Face dynamics, fractional-gate defects, and moving-gate coefficient"}
Fix odd $N\ge3$, rate $\tau\in\{1/2,2\}$, and target $y_j=1+\beta\cos u_j$ with $\beta\in\{0,1\}$. At a training hyperplane $w\cdot x_i=0$ with either of its two tangential orientations, let $g_l^0\in\{0,1\}$ denote the binary gate at node $l\ne i$, and define the self and ambient normal drives from the population residual $r^*(t)=-e^{-tA^*}y$:
$$
s(t)=-\frac{r_i^*(t)}{N},
\qquad u(t)=-\frac{1}{N}\sum_{l\ne i} g_l^0 (x_l\cdot x_i)\,r_l^*(t).
$$
For initial normal label $z\in\mathbb R$, an admissible two-branch scalar characteristic pair $(z_+,z_-)$ with measurable gates $(g_+,g_-)$ satisfies $z_\pm(0)=z$, $g_\pm(t,z)\in\partial[z_\pm(t)]_+$, and $\dot z_\pm=\pm(u+s g_\pm)$ almost everywhere. Writing $g_0(z)=\mathbf 1_{\{z>0\}}$, define the first and second fractional-gate defects
$$
D_p(t)=\int_{\mathbb R}\big(g_+(t,z)^p+g_-(t,z)^p-2g_0(z)\big)\,dz,
\qquad p\in\{1,2\},
$$
and the single-rate and paired moving-gate coefficients
$$
C_{\tau,N}=\frac{N b_{\tau,N}\tau^2}{2\pi}\sum_{i=0}^{N-1}\sum_{\text{two orientations}}
\int_0^\infty\big[(s/2-u)D_1(t)-s D_2(t)\big]\,dt,
$$
and $\kappa_{\rm mir}^{h}(N)=C_{2,N}-C_{1/2,N}$, where on the resonant slow three-node face ($N=3$, $\beta=1$, $\tau=1/2$) captured mass is released immediately upon reversal from attraction to repulsion (either outgoing side yields the same projected integral). [Scalar face paths](../formal/KappaPathTrace.lean#L24-L37) · [Gate defects](../formal/KappaGateEnvelope.lean#L11-L19) · [Paired face coefficient](../formal/ReLUHeadlinePrefix.lean#L26-L89)
:::

### Theorem 1. Smooth activations and globally frozen ReLU gates

Fix an odd integer $N\ge3$ and any label vector $y\in\mathbb R^N$ with $Q_Ny=1$.

1. *Smooth $C^3$ inverse-width laws.* Let $\sigma\in C^3(\mathbb R)$ have uniformly bounded first, second, and third derivatives, and assume the population Gram $A^*$ is positive definite at both rates $\tau\in\{1/2,2\}$. Then global measurable mirrored ODE solutions exist, and there are constants $b,c,C>0$ (independent of width and time) such that for every positive even $m=2L$,
$$
\sup_{0\le t\le e^{cm}} |S_m(t)|\le \frac{C}{m}.
$$
Moreover, for all sufficiently large even $m$ there exists one measurable event $G_m$ common to both rates with $\Pr(G_m)\ge1/2$ and $\Pr(G_m^c)\le 4N^2e^{-b m}$ on which both parameter paths converge, their limits interpolate every training label ($r(\infty)=0$), both circle readouts converge, and
$$
|c_N(\infty)-s_{m\mid G_m}(\infty)|\le \frac{C}{m}.
$$
2. *Globally frozen ReLU.* Globally frozen ReLU satisfies all conclusions of (1) together with the *unconditional* infinite-time estimate $|S_m(\infty)|\le C/m$ for every positive even $m$.
3. *Universal polynomial all-seed length bounds for ReLU.* For both frozen and live ReLU at fixed $N,y,\tau>0$, every initial state $\theta(0)$ and every global Clarke flow has finite parameter length and a circle-readout limit: setting $B=1+m+\|\theta(0)\|_\infty$ and $\|v\|_\tau^2=\sum_k(v_{a_k}^2+\|v_{w_k}\|_2^2/\tau)$, there exists $C=C(N,y,\tau)>0$ independent of $m$ and $\theta(0)$ such that total weighted length is at most $CB^{18}$ and $|Y_{\tau,m}(\infty)|\le CB^{37}$.
4. *Sharpness of smooth infinite-time conditioning.* On $N=3$ with $y_j=1+\cos u_j$, there exists a bounded $C^\infty$ activation $\sigma$ with all derivatives uniformly bounded and strictly positive-definite population Grams at both rates (hence satisfying (1)) such that for every $m=6b$ with integer $b\ge8$, there is a measurable event $E_b$ of seeds on which both rates converge and interpolate, yet $\mathbb E[(D_m(\infty))_+\mathbf 1_{E_b}]=+\infty$; in particular $D_m(\infty)$ is not integrable. [Smooth and frozen laws](../formal/HeadlineSmooth.lean#L183-L244) · [All-seed length estimates](../formal/StrataEndpoint.lean#L485-L511) · [Mathlib-only statement](../Challenge/Basic.lean#L63-L211) · [Proof](../Solution/Basic.lean#L160-L482)

### Theorem 2. Signed endpoint law for moving ReLU gates

Fix an odd integer $N\ge3$ and take either $y_j=1+\cos u_j$ (mixed, $h=\mathrm{mix}$) or $y_j=1$ (constant, $h=\mathrm{const}$).

1. For every $L\ge1$, measurable selections of global Clarke flows exist, and for every measurable selection, $Y_{\tau,2L}(t)\to Y_{\tau,2L}(\infty)$ pointwise for every seed at both rates and the endpoint contrast $D_{2L}(\infty)$ is integrable under the Gaussian law.
2. The deterministic coefficient $\kappa_{\rm mir}^h(N)$ of Definition 2.3 is strictly positive, and for *every* sequence of measurable selections of global Clarke flows,
$$
\lim_{L\to\infty}\sqrt{2L}\,S_{2L}(\infty)=\kappa_{\rm mir}^{h}(N)>0.
$$
In particular, $\lim_{L\to\infty}(2L)\,S_{2L}(\infty)=+\infty$, so an $O(1/m)$ signed endpoint law fails for live ReLU on every odd grid $N\ge3$. [Coupled endpoint laws](../formal/HeadlineReLUComplete.lean#L19-L64) · [Measurable global selections](../formal/ReLUClarkeExperiment.lean#L20-L65) · [Mathlib-only statement](../Challenge/Basic.lean#L233-L311) · [Proof](../Solution/Basic.lean#L485-L613)

### Theorem 3. Target dependence and pure sliding

Let $\kappa_{\rm mir}^{\rm mix}(N)$ and $\kappa_{\rm mir}^{\rm const}(N)$ be the fixed-grid moving-ReLU endpoint coefficients of Theorem 2.

1. *Mixed-target continuum limit.* Along odd integers $N\to\infty$,
$$
\frac{\kappa_{\rm mir}^{\rm mix}(N)}{N}\longrightarrow L_{\rm mix}
=\frac{128}{96+9\pi^2}-\frac{32}{120+9\pi^2}
\;\in\;(0.53930430860,\,0.53930430862).
$$
2. *Constant-target limit.* As $N\to\infty$,
$$
\kappa_{\rm mir}^{\rm const}(N)\longrightarrow \frac{21\pi^3}{800}
\;\in\;(0.81391476285786,\,0.81391476285788),
\qquad \frac{\kappa_{\rm mir}^{\rm const}(N)}{N}\longrightarrow 0.
$$
3. *Pure sliding on the constant target.* At every constant-target face on odd $N\ge3$, for either rate $\tau\in\{1/2,2\}$ (with $\lambda=\lambda_{0,N}(\tau)$), either tangential orientation, and every admissible scalar characteristic pair, one has for Lebesgue-almost every $t>0$:
$$
D_1(t)=0,\qquad D_2(t)=-\frac{1-e^{-\lambda t}}{4N\lambda}<0.
$$
[Coefficient limits and sliding moments](../formal/HeadlineReLU.lean#L165-L202) · [Mathlib-only statement](../Challenge/Basic.lean#L328-L420) · [Proof](../Solution/Basic.lean#L616-L832)

::: {#rem-ml-significance .remark title="Significance in machine learning theory and relation to prior work"}
Theorems 1–3 turn the qualitative smooth-versus-ReLU discrepancy observed in finite-width heuristics [@aitken2020, Theorem 1 and Table 1] into an unconditional mathematical separation with four implications for deep learning theory:

1. *Breakdown of $1/m$ perturbative expansions.* Under mirrored initialization [@zhang2020], smooth activations satisfy the $O(1/m)$ scaling predicted by the neural tangent hierarchy [@huang2020, Corollary 2.4], diagrammatic $1/m$ expansions [@dyer2020], and effective field theories [@roberts2022]. Theorem 2 proves that this scaling fails at the leading exponent for live ReLU: $mS_m(\infty)\to+\infty$ on every odd grid $N\ge3$.
2. *Causal isolation of gate crossings and Filippov sliding.* Globally frozen ReLU updates both layers from the identical initialization and almost surely the identical initial tangent kernel, yet obeys $|S_m(\infty)|\le C/m$ (Theorem 1). The $\Theta(m^{-1/2})$ bias is therefore isolated strictly to activation-boundary crossings and sliding. In Theorem 3(3), $D_1(t)=0$ a.e. while $D_2(t)<0$ survives exclusively because fractional Filippov sliding gates [@filippov1988] satisfy $g^2<g$ on $(0,1)$, proving that nonsmooth sliding produces a leading-order macroscopic bias.
3. *Breakdown of kernel-level target invariance.* Both $y_j=1$ and $y_j=1+\cos u_j$ have grid mean $1$ and therefore identical infinite-width NTK benchmarks $c_N(\infty)$ on every grid. Moving ReLU gates break this invariance at leading finite-width order: $\Theta(N/\sqrt m)$ versus $\Theta(1/\sqrt m)$ (Theorem 3), injecting target-geometry-dependent inductive bias even inside NTK parameterization before entering $\mu$P feature-learning scalings [@yang2021].
4. *Sharpness of infinite-time conditioning versus ReLU homogeneity.* Theorem 1(4) shows that uniformly bounded derivatives of all orders and exponential good-event concentration do not guarantee integrability of infinite-time expectations, whereas ReLU's homogeneity provides universal polynomial all-seed length bounds (Theorem 1(3)) yielding unconditional endpoint integrability across all Clarke selections.
:::

## Population NTK benchmark on the circle

::: {#prop-pop-kernel .proposition title="Polar ReLU tangent kernel, sampled spectrum, and strict rate ordering"}
Let $k_\tau$ be the initialization-averaged tangent kernel of either the globally frozen or live ReLU model at hidden rate $\tau\ge0$. For unit inputs at geodesic angle $d\in[0,\pi]$:

1. The population kernel is isotropic and equals
$$
k_\tau(d)=\frac{\sin d+(1+\tau)(\pi-d)\cos d}{2\pi}.
$$
2. Its even Fourier coefficients satisfy $\widehat k_\tau(0)=(2+\tau)/\pi^2$ and $\widehat k_\tau(1)=(1+\tau)/8$, and on the regular $N$-point grid the eigenvalue of mode $j$ is the aliased series $\lambda_{j,N}(\tau)=\sum_{n\equiv j\pmod N}\widehat k_\tau(n)$.
3. For every odd $N\ge3$, the population Gram $A^*$ is positive definite at $\tau\in\{1/2,2\}$ and satisfies the strict ordering $b_{1/2,N}>b_{2,N}$, hence $c_N(\infty)>0$. [Gaussian moments and angular kernel](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleKernelIdentification.lean#L84) · [Sampled spectrum](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleGridSpectrum.lean#L241) · [Strict rate ordering](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleFiniteCoefficient.lean#L184)
:::

::: {.proof}
Because frozen and live ReLU share the same initial derivatives away from zero projections, both have the same single-triple Gaussian expectation $k_\tau(x(0),x(d))=\mathbb E[U_+V_+]+\tau\mathbb E[a^2]\cos d\,\mathbb P(U>0,V>0)$ where $U=w\cdot x(0)$, $V=w\cdot x(d)$, and $\mathbb E[a^2]=1$. Writing $w=R x(\phi)$ with $\phi\sim\mathrm{Unif}[0,2\pi)$ independent of $R$ and $\mathbb E[R^2]=2$, the overlap arc $\{U>0,V>0\}$ has length $\pi-d$. Integrating $R^2\cos\phi\cos(\phi-d)$ and $1$ over that arc yields half the order-one and order-zero arc-cosine kernels [@cho2009]:
$$
\mathbb E[U_+V_+]=\frac{\sin d+(\pi-d)\cos d}{2\pi},
\qquad \mathbb P(U>0,V>0)=\frac{\pi-d}{2\pi},
$$
which gives (1). Integrating $k_\tau(d)$ against $1$ and $\cos d$ on $[0,\pi]$ gives $\widehat k_\tau(0)=(2+\tau)/\pi^2$ and $\widehat k_\tau(1)=(1+\tau)/8$. Evaluating Fourier harmonics on the $N$th roots of unity identifies modes modulo $N$, yielding $\lambda_{j,N}(\tau)=\sum_{n\equiv j\pmod N}\widehat k_\tau(n)$. Because the zero-residue alias weight relative to $\widehat k_\tau(0)$ increases strictly with $\tau$, one obtains $b_{1/2,N}>b_{2,N}$ and $c_N(\infty)=N^2(b_{1/2,N}-b_{2,N})>0$.
:::

::: {#cor-n3-benchmark .corollary title="Three-node eigenvalues, population residual, and benchmark"}
On $N=3$, letting $D=k_\tau(0)$ and $E=k_\tau(2\pi/3)$, the constant and first-cosine eigenvalues are $\lambda_{0,3}(\tau)=(D+2E)/3$ and $\lambda_{1,3}(\tau)=(D-E)/3$. For $y_i=1+\beta\cos u_i$, the population residual is
$$
r_i^*(t)=-e^{-\lambda_{0,3}(\tau)t}-\beta\cos u_i\,e^{-\lambda_{1,3}(\tau)t},
$$
and the infinite-time benchmark is independent of $\beta$, with $b_{1/2,3}\approx0.979688$, $b_{2,3}\approx0.953114$, and $c_3(\infty)=9(b_{1/2,3}-b_{2,3})\approx0.239159$. [Three-node eigenvalues](../formal/N3RateData.lean#L12-L13) · [Population residual](../formal/ReLUTargetModes.lean#L87-L95) · [Exact benchmark formula](../formal/HeadlineReLU.lean#L61-L68) · [Numerical values](../experiments/kernel-reference.csv)
:::

::: {.proof}
Every row of the $3\times3$ circulant matrix $A^*$ has one diagonal entry $D/3$ and two equal off-diagonal entries $E/3$, so $\mathbf 1$ and $(\cos u_i)_{i=0}^2$ are eigenvectors with eigenvalues $(D+2E)/3$ and $(D-E)/3$. Solving $\dot r^*=-A^* r^*$ from $r^*(0)=-y$ gives the displayed formula. Because $\sum_{i=0}^2\cos u_i=0$, the cosine mode contributes zero to the circle average $q^* r^*$, leaving $c_3(\infty)$ independent of $\beta$.
:::
