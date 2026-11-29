<a id="manuscript"></a>

# Moving ReLU Gates Break the $`O(1/m)`$ Finite-Width Bias Law: <span class="subtitle">A Machine-Checked Separation</span>

**Author** Zach Conn

**Abstract.** Perturbative finite-width expansions around the Neural Tangent Kernel (NTK) predict $`O(1/m)`$ signed corrections under mirrored initialization. We establish a machine-checked mathematical separation proving that this $`O(1/m)`$ law breaks down at leading order to $`\Theta(m^{-1/2})`$ for ReLU networks strictly because activation boundaries move. Comparing two shared-seed, bias-free two-layer networks trained on any fixed odd $`N`$-point circle grid ($`N\ge3`$) with hidden-layer learning rates $`\tau\in\{1/2,2\}`$ against their infinite-width NTK contrast, we prove three theorems in Lean 4: (1) smooth $`C^3`$ activations with bounded first three derivatives and positive-definite population Grams obey an $`O(1/m)`$ signed bias over exponentially long windows and on a high-probability interpolating event—with a bounded $`C^\infty`$ counterexample showing infinite-time conditioning is necessary—whereas globally frozen-gate ReLU obeys $`|S_m(\infty)|\le C/m`$ unconditionally; (2) live moving-gate ReLU obeys $`\sqrt{m}\,S_m(\infty)\to\kappa_{\mathrm{mir}}^h(N)>0`$ for every measurable selection of global Clarke flows on both $`y_j=1`$ and $`y_j=1+\cos(2\pi j/N)`$; and (3) although both targets share the same infinite-width NTK contrast, moving gates separate their large-grid scalings to $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)/N\to L_{\mathrm{mix}}\approx0.5393`$ versus $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)\to 21\pi^3/800\approx0.8139`$, with the constant-target bias driven exclusively by Filippov sliding ($`D_1=0`$, $`D_2<0`$ a.e.). On $`N=3`$, a prespecified extrapolation from networks up to $`2^{31}`$ neurons gives $`1.304832`$, matching the face-integral value $`1.304715`$.

**Contents** [Proof of Theorem 1: Smooth and frozen inverse-width laws](#smooth-proof) · [Proofs of Theorems 2 and 3: Moving ReLU gates](#relu-proof) · [Empirical study](#empirical-study) · [References](#references) · [Appendix A. Numerical methods and uncertainty](#numerical-appendix) · [Appendix B. Statement audit](#statement-audit) · [PDF](paper.pdf) · [Offline HTML](paper.html)

<a id="manuscript--introduction"></a>

## Introduction

In the infinite-width Neural Tangent Kernel (NTK) limit ([Jacot et al. 2018](#ref-jacot2018)), gradient flow on squared loss reduces to lazy training around the initial linearization ([Chizat et al. 2019](#ref-chizat2019)). Systematic finite-width expansions—including the neural tangent hierarchy ([Huang and Yau 2020](#ref-huang2020)), Feynman-diagrammatic asymptotics ([Dyer and Gur-Ari 2020](#ref-dyer2020)), and effective field theories of wide networks ([Roberts et al. 2022](#ref-roberts2022))—treat finite-width corrections as analytic series in inverse width $`1/m`$. Antisymmetrical (mirrored) initialization ([Zhang et al. 2020](#ref-zhang2020)) eliminates the $`O(1)`$ initial-output fluctuation and cancels first-order kernel drift, so smooth activations obey an $`O(1/m)`$ signed bias law.

Earlier work introduced a paired hidden-layer learning-rate experiment on the unit circle, comparing two networks initialized from the same weights and trained at hidden rates $`\tau=1/2`$ and $`\tau=2`$ against the infinite-width tangent-kernel contrast ([Conn 2026](#ref-conn2026)). Here we establish a machine-checked mathematical separation on every fixed odd circle grid of size $`N\ge3`$: smooth $`C^3`$ activations with bounded derivatives and globally frozen-gate ReLU both obey $`O(1/m)`$ signed bias laws (with a bounded $`C^\infty`$ counterexample showing infinite-time conditioning is sharp for smooth networks), whereas live moving-gate ReLU breaks $`O(1/m)`$ unconditionally to a strictly positive $`\Theta(m^{-1/2})`$ endpoint bias across every measurable selection of global Clarke flows, with distinct large-grid scalings $`\Theta(N/\sqrt m)`$ versus $`\Theta(1/\sqrt m)`$ driven on the constant target exclusively by Filippov sliding. All mathematical statements and proofs are verified in Lean 4 and Mathlib ([Moura and Ullrich 2021](#ref-demoura2021); [The mathlib Community 2020](#ref-mathlib2020)); empirical calibrations up to $`2^{31}`$ neurons appear in Section 6, and a complete declaration-by-declaration audit appears in Appendix B ([statement audit](#statement-audit)).

<a id="manuscript--setup-and-main-results"></a>

## Setup and main results

<a id="manuscript--def-experiment"></a>

**Definition 2.1 (Circle grid, mirrored Gaussian initialization, and paired flows).** For an integer $`N\ge3`$, write $`x(u)=(\cos u,\sin u)`$ and $`x_j=x(u_j)`$ at $`u_j=2\pi j/N`$ ($`0\le j<N`$). Define the circular and grid averages
``` math
Qh=\frac{1}{2\pi}\int_0^{2\pi} h(x(u))\,du,
\qquad Q_N h=\frac{1}{N}\sum_{j=0}^{N-1}h(x_j),
```
using the same notation $`Q_N y=N^{-1}\sum_{j=0}^{N-1}y_j`$ for label vectors $`y\in\mathbb R^N`$. For width $`m=2L`$ and activation $`\sigma`$, a bias-free two-layer network with parameters $`\theta=(a_k,w_k)_{k=1}^m\in(\mathbb R\times\mathbb R^2)^m`$ has output, training residual, and empirical loss
``` math
f_\theta(x)=\frac{1}{\sqrt m}\sum_{k=1}^m a_k\sigma(w_k\cdot x),
\qquad r_j(\theta)=f_\theta(x_j)-y_j,
\qquad \mathcal L(\theta)=\frac{1}{2N}\sum_{j=0}^{N-1}r_j(\theta)^2.
```
Under *mirrored Gaussian initialization* ([Zhang et al. 2020](#ref-zhang2020)), draw $`L`$ independent triples $`z_j=(a_j,w_j)\sim\mathcal N(0,I_3)`$ and pair each with $`(-a_j,w_j)`$ so that $`f_{\theta(0)}\equiv 0`$ and $`r(0)=-y`$. Given a hidden learning-rate ratio $`\tau\in\{1/2,2\}`$ and readout rate $`1`$, both training copies start from the same mirrored draw $`\theta(0)`$ and evolve according to one of three models:

1.  *Smooth model:* $`\sigma\in C^3(\mathbb R)`$ and $`\dot a_k=-\partial_{a_k}\mathcal L(\theta)`$, $`\dot w_k=-\tau\nabla_{w_k}\mathcal L(\theta)`$ for all $`t\ge0`$.
2.  *Globally frozen ReLU model:* at every training and query input $`x\in S^1`$, the $`k`$th feature is replaced by $`\mathbf 1_{\{w_k(0)\cdot x>0\}}\,w_k(t)\cdot x`$, with both $`a_k`$ and $`w_k`$ trained by the resulting smooth ODE.
3.  *Live (moving-gate) ReLU model:* $`\sigma(s)=[s]_+=\max(s,0)`$, and $`\theta:[0,\infty)\to(\mathbb R\times\mathbb R^2)^m`$ is coordinatewise absolutely continuous on every compact interval $`[0,T]`$ with velocity lying almost everywhere in the closed convex hull of essential limiting values of the weighted negative loss gradient ([Clarke 1990, chap. 2](#ref-clarke1990)). A *measurable selection* assigns each seed $`z\in(\mathbb R\times\mathbb R^2)^L`$ a global solution pair $`(\theta_{1/2},\theta_2)`$ with $`z\mapsto\theta_\tau(t)`$ measurable for every $`t\ge0`$ (allowing arbitrary dependence on $`z`$ and $`\tau`$). [Grid and mirrored network](../formal/MirrorParity.lean#L40-L77) · [Gaussian law](../formal/SmoothCoercivity.lean#L19-L20) · [Clarke selections](../formal/ReLUClarkeExperiment.lean#L20-L34)

<a id="manuscript--def-observable"></a>

**Definition 2.2 (Paired slope, population NTK reference, and signed shortfall).** For a shared-seed pair $`(\theta_{1/2},\theta_2)`$ of width $`m=2L`$, let $`Y_{\tau,m}(t)=Qf_{\theta_\tau(t)}`$ and $`Y_{\tau,m}(\infty)=\lim_{t\to\infty}Y_{\tau,m}(t)`$ when the limit exists. Define the signed two-rate contrast, its Gaussian mean, and the signed shortfall by
``` math
D_m(t)=N^2\big(Y_{1/2,m}(t)-Y_{2,m}(t)\big),
\quad s_m(t)=\mathbb E[D_m(t)],
\quad S_m(t)=c_N(t)-s_m(t),
```
and for any measurable event $`G`$ of positive probability set $`s_{m\mid G}(\infty)=\Pr(G)^{-1}\,\mathbb E[D_m(\infty)\mathbf 1_G]`$. Here $`c_N(t)`$ is the same slow-minus-fast contrast for the population-NTK linear flow $`\dot r^*=-A^* r^*`$, $`r^*(0)=-y`$ ([Jacot et al. 2018](#ref-jacot2018)), where $`k_\tau`$ is the initialization-averaged tangent kernel, $`A^*_{ij}=k_\tau(x_i,x_j)/N`$, $`\lambda_{0,N}(\tau)`$ is the eigenvalue of $`A^*`$ on the constant grid vector, and $`k_0(\tau)=Q[k_\tau(\cdot,x_0)]`$. When $`Q_Ny=1`$ and $`A^*`$ is positive definite, rotational invariance gives
``` math
c_N(t)=N^2\Big(b_{1/2,N}\big(1-e^{-\lambda_{0,N}(1/2)t}\big)-b_{2,N}\big(1-e^{-\lambda_{0,N}(2)t}\big)\Big),
\quad b_{\tau,N}=\frac{k_0(\tau)}{\lambda_{0,N}(\tau)},
```
with infinite-time benchmark $`c_N(\infty)=N^2(b_{1/2,N}-b_{2,N})`$. [Paired observable](../formal/SmoothBias.lean#L28-L64) · [Population slope](../formal/SmoothPopulationSlope.lean#L208-L295) · [Shortfall identity](../formal/HeadlineSmooth.lean#L62-L76)

<a id="manuscript--def-face-coeff"></a>

**Definition 2.3 (Face dynamics, fractional-gate defects, and moving-gate coefficient).** Fix odd $`N\ge3`$, rate $`\tau\in\{1/2,2\}`$, and target $`y_j=1+\beta\cos u_j`$ with $`\beta\in\{0,1\}`$. At a training hyperplane $`w\cdot x_i=0`$ with either of its two tangential orientations, let $`g_l^0\in\{0,1\}`$ denote the binary gate at node $`l\ne i`$, and define the self and ambient normal drives from the population residual $`r^*(t)=-e^{-tA^*}y`$:
``` math
s(t)=-\frac{r_i^*(t)}{N},
\qquad u(t)=-\frac{1}{N}\sum_{l\ne i} g_l^0 (x_l\cdot x_i)\,r_l^*(t).
```
For initial normal label $`z\in\mathbb R`$, an admissible two-branch scalar characteristic pair $`(z_+,z_-)`$ with measurable gates $`(g_+,g_-)`$ satisfies $`z_\pm(0)=z`$, $`g_\pm(t,z)\in\partial[z_\pm(t)]_+`$, and $`\dot z_\pm=\pm(u+s g_\pm)`$ almost everywhere. Writing $`g_0(z)=\mathbf 1_{\{z>0\}}`$, define the first and second fractional-gate defects
``` math
D_p(t)=\int_{\mathbb R}\big(g_+(t,z)^p+g_-(t,z)^p-2g_0(z)\big)\,dz,
\qquad p\in\{1,2\},
```
and the single-rate and paired moving-gate coefficients
``` math
C_{\tau,N}=\frac{N b_{\tau,N}\tau^2}{2\pi}\sum_{i=0}^{N-1}\sum_{\text{two orientations}}
\int_0^\infty\big[(s/2-u)D_1(t)-s D_2(t)\big]\,dt,
```
and $`\kappa_{\mathrm{mir}}^{h}(N)=C_{2,N}-C_{1/2,N}`$, where on the resonant slow three-node face ($`N=3`$, $`\beta=1`$, $`\tau=1/2`$) captured mass is released immediately upon reversal from attraction to repulsion (either outgoing side yields the same projected integral). [Scalar face paths](../formal/KappaPathTrace.lean#L24-L37) · [Gate defects](../formal/KappaGateEnvelope.lean#L11-L19) · [Paired face coefficient](../formal/ReLUHeadlinePrefix.lean#L26-L89)

<a id="manuscript--theorem-1.-smooth-activations-and-globally-frozen-relu-gates"></a>

### Theorem 1. Smooth activations and globally frozen ReLU gates

Fix an odd integer $`N\ge3`$ and any label vector $`y\in\mathbb R^N`$ with $`Q_Ny=1`$.

1.  *Smooth $`C^3`$ inverse-width laws.* Let $`\sigma\in C^3(\mathbb R)`$ have uniformly bounded first, second, and third derivatives, and assume the population Gram $`A^*`$ is positive definite at both rates $`\tau\in\{1/2,2\}`$. Then global measurable mirrored ODE solutions exist, and there are constants $`b,c,C>0`$ (independent of width and time) such that for every positive even $`m=2L`$,
    ``` math
    \sup_{0\le t\le e^{cm}} |S_m(t)|\le \frac{C}{m}.
    ```
    Moreover, for all sufficiently large even $`m`$ there exists one measurable event $`G_m`$ common to both rates with $`\Pr(G_m)\ge1/2`$ and $`\Pr(G_m^c)\le 4N^2e^{-b m}`$ on which both parameter paths converge, their limits interpolate every training label ($`r(\infty)=0`$), both circle readouts converge, and
    ``` math
    |c_N(\infty)-s_{m\mid G_m}(\infty)|\le \frac{C}{m}.
    ```
2.  *Globally frozen ReLU.* Globally frozen ReLU satisfies all conclusions of (1) together with the *unconditional* infinite-time estimate $`|S_m(\infty)|\le C/m`$ for every positive even $`m`$.
3.  *Universal polynomial all-seed length bounds for ReLU.* For both frozen and live ReLU at fixed $`N,y,\tau>0`$, every initial state $`\theta(0)`$ and every global Clarke flow has finite parameter length and a circle-readout limit: setting $`B=1+m+\|\theta(0)\|_\infty`$ and $`\|v\|_\tau^2=\sum_k(v_{a_k}^2+\|v_{w_k}\|_2^2/\tau)`$, there exists $`C=C(N,y,\tau)>0`$ independent of $`m`$ and $`\theta(0)`$ such that total weighted length is at most $`CB^{18}`$ and $`|Y_{\tau,m}(\infty)|\le CB^{37}`$.
4.  *Sharpness of smooth infinite-time conditioning.* On $`N=3`$ with $`y_j=1+\cos u_j`$, there exists a bounded $`C^\infty`$ activation $`\sigma`$ with all derivatives uniformly bounded and strictly positive-definite population Grams at both rates (hence satisfying (1)) such that for every $`m=6b`$ with integer $`b\ge8`$, there is a measurable event $`E_b`$ of seeds on which both rates converge and interpolate, yet $`\mathbb E[(D_m(\infty))_+\mathbf 1_{E_b}]=+\infty`$; in particular $`D_m(\infty)`$ is not integrable. [Smooth and frozen laws](../formal/HeadlineSmooth.lean#L183-L244) · [All-seed length estimates](../formal/StrataEndpoint.lean#L485-L511) · [Mathlib-only statement](../Challenge/Basic.lean#L63-L211) · [Proof](../Solution/Basic.lean#L160-L482)

<a id="manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates"></a>

### Theorem 2. Signed endpoint law for moving ReLU gates

Fix an odd integer $`N\ge3`$ and take either $`y_j=1+\cos u_j`$ (mixed, $`h=\mathrm{mix}`$) or $`y_j=1`$ (constant, $`h=\mathrm{const}`$).

1.  For every $`L\ge1`$, measurable selections of global Clarke flows exist, and for every measurable selection, $`Y_{\tau,2L}(t)\to Y_{\tau,2L}(\infty)`$ pointwise for every seed at both rates and the endpoint contrast $`D_{2L}(\infty)`$ is integrable under the Gaussian law.
2.  The deterministic coefficient $`\kappa_{\mathrm{mir}}^h(N)`$ of Definition 2.3 is strictly positive, and for *every* sequence of measurable selections of global Clarke flows,
    ``` math
    \lim_{L\to\infty}\sqrt{2L}\,S_{2L}(\infty)=\kappa_{\mathrm{mir}}^{h}(N)>0.
    ```
    In particular, $`\lim_{L\to\infty}(2L)\,S_{2L}(\infty)=+\infty`$, so an $`O(1/m)`$ signed endpoint law fails for live ReLU on every odd grid $`N\ge3`$. [Coupled endpoint laws](../formal/HeadlineReLUComplete.lean#L19-L64) · [Measurable global selections](../formal/ReLUClarkeExperiment.lean#L20-L65) · [Mathlib-only statement](../Challenge/Basic.lean#L233-L311) · [Proof](../Solution/Basic.lean#L485-L613)

<a id="manuscript--theorem-3.-target-dependence-and-pure-sliding"></a>

### Theorem 3. Target dependence and pure sliding

Let $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)`$ and $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)`$ be the fixed-grid moving-ReLU endpoint coefficients of [Theorem 2](#manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates).

1.  *Mixed-target continuum limit.* Along odd integers $`N\to\infty`$,
    ``` math
    \frac{\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)}{N}\longrightarrow L_{\mathrm{mix}}
    =\frac{128}{96+9\pi^2}-\frac{32}{120+9\pi^2}
    \;\in\;(0.53930430860,\,0.53930430862).
    ```
2.  *Constant-target limit.* As $`N\to\infty`$,
    ``` math
    \kappa_{\mathrm{mir}}^{\mathrm{const}}(N)\longrightarrow \frac{21\pi^3}{800}
    \;\in\;(0.81391476285786,\,0.81391476285788),
    \qquad \frac{\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)}{N}\longrightarrow 0.
    ```
3.  *Pure sliding on the constant target.* At every constant-target face on odd $`N\ge3`$, for either rate $`\tau\in\{1/2,2\}`$ (with $`\lambda=\lambda_{0,N}(\tau)`$), either tangential orientation, and every admissible scalar characteristic pair, one has for Lebesgue-almost every $`t>0`$:
    ``` math
    D_1(t)=0,\qquad D_2(t)=-\frac{1-e^{-\lambda t}}{4N\lambda}<0.
    ```
    [Coefficient limits and sliding moments](../formal/HeadlineReLU.lean#L165-L202) · [Mathlib-only statement](../Challenge/Basic.lean#L328-L420) · [Proof](../Solution/Basic.lean#L616-L832)

<a id="manuscript--rem-ml-significance"></a>

**Remark 2.4 (Significance in machine learning theory and relation to prior work).** Theorems 1–3 turn the qualitative smooth-versus-ReLU discrepancy observed in finite-width heuristics ([Aitken and Gur-Ari 2020](#ref-aitken2020), Theorem 1 and Table 1) into an unconditional mathematical separation with four implications for deep learning theory:

1.  *Breakdown of $`1/m`$ perturbative expansions.* Under mirrored initialization ([Zhang et al. 2020](#ref-zhang2020)), smooth activations satisfy the $`O(1/m)`$ scaling predicted by the neural tangent hierarchy ([Huang and Yau 2020](#ref-huang2020), Corollary 2.4), diagrammatic $`1/m`$ expansions ([Dyer and Gur-Ari 2020](#ref-dyer2020)), and effective field theories ([Roberts et al. 2022](#ref-roberts2022)). [Theorem 2](#manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates) proves that this scaling fails at the leading exponent for live ReLU: $`mS_m(\infty)\to+\infty`$ on every odd grid $`N\ge3`$.
2.  *Causal isolation of gate crossings and Filippov sliding.* Globally frozen ReLU updates both layers from the identical initialization and almost surely the identical initial tangent kernel, yet obeys $`|S_m(\infty)|\le C/m`$ (Theorem 1). The $`\Theta(m^{-1/2})`$ bias is therefore isolated strictly to activation-boundary crossings and sliding. In Theorem 3(3), $`D_1(t)=0`$ a.e. while $`D_2(t)<0`$ survives exclusively because fractional Filippov sliding gates ([Filippov 1988](#ref-filippov1988)) satisfy $`g^2<g`$ on $`(0,1)`$, proving that nonsmooth sliding produces a leading-order macroscopic bias.
3.  *Breakdown of kernel-level target invariance.* Both $`y_j=1`$ and $`y_j=1+\cos u_j`$ have grid mean $`1`$ and therefore identical infinite-width NTK benchmarks $`c_N(\infty)`$ on every grid. Moving ReLU gates break this invariance at leading finite-width order: $`\Theta(N/\sqrt m)`$ versus $`\Theta(1/\sqrt m)`$ (Theorem 3), injecting target-geometry-dependent inductive bias even inside NTK parameterization before entering $`\mu`$P feature-learning scalings ([Yang and Hu 2021](#ref-yang2021)).
4.  *Sharpness of infinite-time conditioning versus ReLU homogeneity.* Theorem 1(4) shows that uniformly bounded derivatives of all orders and exponential good-event concentration do not guarantee integrability of infinite-time expectations, whereas ReLU’s homogeneity provides universal polynomial all-seed length bounds (Theorem 1(3)) yielding unconditional endpoint integrability across all Clarke selections.

<a id="manuscript--population-ntk-benchmark-on-the-circle"></a>

## Population NTK benchmark on the circle

<a id="manuscript--prop-pop-kernel"></a>

**Proposition 3.1 (Polar ReLU tangent kernel, sampled spectrum, and strict rate ordering).** Let $`k_\tau`$ be the initialization-averaged tangent kernel of either the globally frozen or live ReLU model at hidden rate $`\tau\ge0`$. For unit inputs at geodesic angle $`d\in[0,\pi]`$:

1.  The population kernel is isotropic and equals
    ``` math
    k_\tau(d)=\frac{\sin d+(1+\tau)(\pi-d)\cos d}{2\pi}.
    ```
2.  Its even Fourier coefficients satisfy $`\widehat k_\tau(0)=(2+\tau)/\pi^2`$ and $`\widehat k_\tau(1)=(1+\tau)/8`$, and on the regular $`N`$-point grid the eigenvalue of mode $`j`$ is the aliased series $`\lambda_{j,N}(\tau)=\sum_{n\equiv j\pmod N}\widehat k_\tau(n)`$.
3.  For every odd $`N\ge3`$, the population Gram $`A^*`$ is positive definite at $`\tau\in\{1/2,2\}`$ and satisfies the strict ordering $`b_{1/2,N}>b_{2,N}`$, hence $`c_N(\infty)>0`$. [Gaussian moments and angular kernel](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleKernelIdentification.lean#L84) · [Sampled spectrum](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleGridSpectrum.lean#L241) · [Strict rate ordering](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleFiniteCoefficient.lean#L184)

*Proof.* Because frozen and live ReLU share the same initial derivatives away from zero projections, both have the same single-triple Gaussian expectation $`k_\tau(x(0),x(d))=\mathbb E[U_+V_+]+\tau\mathbb E[a^2]\cos d\,\mathbb P(U>0,V>0)`$ where $`U=w\cdot x(0)`$, $`V=w\cdot x(d)`$, and $`\mathbb E[a^2]=1`$. Writing $`w=R x(\phi)`$ with $`\phi\sim\mathrm{Unif}[0,2\pi)`$ independent of $`R`$ and $`\mathbb E[R^2]=2`$, the overlap arc $`\{U>0,V>0\}`$ has length $`\pi-d`$. Integrating $`R^2\cos\phi\cos(\phi-d)`$ and $`1`$ over that arc yields half the order-one and order-zero arc-cosine kernels ([Cho and Saul 2009](#ref-cho2009)):
``` math
\mathbb E[U_+V_+]=\frac{\sin d+(\pi-d)\cos d}{2\pi},
\qquad \mathbb P(U>0,V>0)=\frac{\pi-d}{2\pi},
```
which gives (1). Integrating $`k_\tau(d)`$ against $`1`$ and $`\cos d`$ on $`[0,\pi]`$ gives $`\widehat k_\tau(0)=(2+\tau)/\pi^2`$ and $`\widehat k_\tau(1)=(1+\tau)/8`$. Evaluating Fourier harmonics on the $`N`$th roots of unity identifies modes modulo $`N`$, yielding $`\lambda_{j,N}(\tau)=\sum_{n\equiv j\pmod N}\widehat k_\tau(n)`$. Because the zero-residue alias weight relative to $`\widehat k_\tau(0)`$ increases strictly with $`\tau`$, one obtains $`b_{1/2,N}>b_{2,N}`$ and $`c_N(\infty)=N^2(b_{1/2,N}-b_{2,N})>0`$. <span class="qed">□</span>

<a id="manuscript--cor-n3-benchmark"></a>

**Corollary 3.2 (Three-node eigenvalues, population residual, and benchmark).** On $`N=3`$, letting $`D=k_\tau(0)`$ and $`E=k_\tau(2\pi/3)`$, the constant and first-cosine eigenvalues are $`\lambda_{0,3}(\tau)=(D+2E)/3`$ and $`\lambda_{1,3}(\tau)=(D-E)/3`$. For $`y_i=1+\beta\cos u_i`$, the population residual is
``` math
r_i^*(t)=-e^{-\lambda_{0,3}(\tau)t}-\beta\cos u_i\,e^{-\lambda_{1,3}(\tau)t},
```
and the infinite-time benchmark is independent of $`\beta`$, with $`b_{1/2,3}\approx0.979688`$, $`b_{2,3}\approx0.953114`$, and $`c_3(\infty)=9(b_{1/2,3}-b_{2,3})\approx0.239159`$. [Three-node eigenvalues](../formal/N3RateData.lean#L12-L13) · [Population residual](../formal/ReLUTargetModes.lean#L87-L95) · [Exact benchmark formula](../formal/HeadlineReLU.lean#L61-L68) · [Numerical values](../experiments/kernel-reference.csv)

*Proof.* Every row of the $`3\times3`$ circulant matrix $`A^*`$ has one diagonal entry $`D/3`$ and two equal off-diagonal entries $`E/3`$, so $`\mathbf 1`$ and $`(\cos u_i)_{i=0}^2`$ are eigenvectors with eigenvalues $`(D+2E)/3`$ and $`(D-E)/3`$. Solving $`\dot r^*=-A^* r^*`$ from $`r^*(0)=-y`$ gives the displayed formula. Because $`\sum_{i=0}^2\cos u_i=0`$, the cosine mode contributes zero to the circle average $`q^* r^*`$, leaving $`c_3(\infty)`$ independent of $`\beta`$. <span class="qed">□</span>

<a id="smooth-proof"></a>

## Proof of Theorem 1: Smooth and frozen inverse-width laws

Throughout this section fix an odd integer $`N\ge3`$, labels $`y\in\mathbb R^N`$ with $`Q_Ny=1`$, and width $`m=2L`$. For either a bounded-$`C^3`$ smooth activation $`\sigma`$ with positive-definite population Gram $`A^*`$ at $`\tau\in\{1/2,2\}`$ or globally frozen ReLU, write $`\langle u,v\rangle_N=N^{-1}\sum_{i=0}^{N-1}u_iv_i`$, $`\|v\|_N^2=\langle v,v\rangle_N`$, $`K_t(x,x')`$ for the empirical tangent kernel weighted by $`\tau`$ on hidden coordinates, and
``` math
(A_t v)_i=\frac1N\sum_{j=0}^{N-1} K_t(x_i,x_j)v_j,
\qquad q_t v=\frac1N\sum_{j=0}^{N-1} Q_x K_t(x,x_j)v_j.
```

<a id="smooth-proof--lem-coercivity"></a>

**Lemma 4.1 (Readout ODE, bounded-neuron coercivity event, and interpolation).** For every mirrored draw and either model (smooth or globally frozen ReLU), the grid residual $`r(t)=f_{\theta(t)}|_{\mathrm{grid}}-y`$ and circle readout $`Y(t)=Qf_{\theta(t)}`$ satisfy
``` math
\dot r(t)=-A_t r(t),\qquad \dot Y(t)=-q_t r(t),\qquad r(0)=-y,\qquad Y(0)=0.
```
Moreover, let $`\lambda>0`$ be strictly below the least eigenvalue of $`A^*`$ at both rates $`\tau\in\{1/2,2\}`$, and set $`k=\lambda/4`$. There exists $`b>0`$ such that for all sufficiently large even $`m=2L`$, there is a common measurable seed event $`G_m`$ satisfying $`\Pr(G_m^c)\le 4N^2e^{-bm}`$ and $`\Pr(G_m)\ge1/2`$ on which, at both rates $`\tau\in\{1/2,2\}`$ and all $`t\ge0`$:

1.  $`\langle v, A_t v\rangle_N\ge k\|v\|_N^2`$ for all $`v\in\mathbb R^N`$;
2.  $`\|r(t)\|_N\le e^{-kt}\|y\|_N`$;
3.  every neuron parameter converges as $`t\to\infty`$, the limit interpolates all labels ($`r(\infty)=0`$), and $`Y(t)`$ converges to a finite limit $`Y(\infty)`$. [Integrated readout equations](../formal/SmoothReadout.lean#L163-L191) · [Bounded-neuron concentration](../formal/SmoothCoercivity.lean#L289-L362) · [Continuation and interpolation](../formal/SmoothInterpolation.lean#L142-L154)

*Proof.* Differentiating $`f_{\theta(t)}(x)`$ along the gradient flow yields $`\dot r=-A_t r`$ and $`\dot Y=-q_t r`$; in the globally frozen model the initial indicator $`\mathbf 1_{\{w_k(0)\cdot x>0\}}`$ is constant in $`t`$, so differentiating under the circle integral applies across the finite measurable hemisphere partition.

For frozen ReLU, strict positivity of $`A^*`$ follows from Proposition 3.1. Truncate the pair sum in $`A_0`$ to pairs with initial norm below a fixed cutoff $`R`$; omitted pairs contribute a positive semidefinite matrix, and the expected retained Gram tends entrywise to $`A^*`$ as $`R\to\infty`$, so a fixed $`R`$ preserves a positive gap at both rates. Because the retained entries are bounded independent averages over $`L=m/2`$ pairs, sub-Gaussian concentration and a union bound over both rates and $`N^2`$ entries produce $`G_m`$ with $`\Pr(G_m^c)\le 4N^2e^{-bm}`$ on which the retained initial Gram has gap at least $`\lambda/2`$.

By continuity, while every retained neuron remains inside a fixed neighborhood of its initialization, the retained (and hence full) Gram $`A_t`$ maintains gap $`\ge k=\lambda/4`$. This implies $`\frac{d}{dt}\|r\|_N^2=-2\langle r,A_t r\rangle_N\le -2k\|r\|_N^2`$, hence $`\|r(t)\|_N\le e^{-kt}\|y\|_N`$ and $`\int_0^t\|r(s)\|_N\,ds\le\|y\|_N/k`$. Since each retained neuron has speed at most $`C m^{-1/2}\|r(t)\|_N`$, its total displacement is strictly smaller than the neighborhood radius for large $`m`$, closing the bootstrap for all $`t\ge0`$. Every non-retained neuron likewise satisfies an integrable speed bound weighted by its own initial norm, so every parameter converges and continuity gives $`r(\infty)=0`$ and convergence of $`Y(t)`$. <span class="qed">□</span>

<a id="smooth-proof--lem-mirror-motion"></a>

**Lemma 4.2 (Mirrored first-variation cancellation and inverse-width kernel comparison).** Let $`M_d=L^{-1}\sum_{j=1}^L(1+\|p_j(0)\|_\infty)^d`$ for the $`L`$ independent initial triples $`p_j(0)=(a_j,w_j)`$, and define the static predictors
``` math
\Phi_t(A,q)=q\int_0^t e^{-sA}y\,ds,\qquad \Phi_\infty(A,q)=qA^{-1}y.
```
On the coercivity event $`G_m`$ of Lemma 4.1, there exists a constant $`C>0`$ (independent of $`m`$, $`t`$, and the draw) such that for all $`t\ge0`$,
``` math
\|A_t-A_0\|\le \frac{C M_4}{m},\qquad \|q_t-q_0\|\le \frac{C M_4}{m},
```
and uniformly for all $`t\in[0,\infty]`$,
``` math
\big|Y(t)-\Phi_t(A_0,q_0)\big|\le \frac{C}{m}(1+M_2)M_4.
```
[Mirrored first variations](../formal/MirrorParity.lean#L498-L580) · [Moving-kernel comparison](../formal/SmoothGoodDynamics.lean#L203-L310)

*Proof.* Consider the mirror involution $`J(a,w)=(-a,w)`$. A single-neuron kernel atom $`K_\tau(x,x';a,w)`$ is even under $`J`$, whereas for any shared residual $`r`$ the velocity field satisfies $`v(J p)=-J v(p)`$ (preserving readout velocity and reversing hidden velocity). Hence the directional derivative of $`K_\tau(x,x';p)+K_\tau(x,x';Jp)`$ vanishes identically at initialization for every shared residual $`r`$, including along the actual nonlinear flow and after circle integration in $`x`$.

Expanding each pair contribution along its parameter displacement—using the uniform bounds on $`\sigma',\sigma'',\sigma'''`$ in the smooth case and exact linearity of frozen features in $`w`$ in the frozen case—leaves a quadratic remainder carrying two factors of $`m^{-1/2}\int_0^t\|r(s)\|_N\,ds`$. On $`G_m`$, Lemma 4.1 bounds $`\int_0^\infty\|r(s)\|_N\,ds\le\|y\|_N/k`$, giving $`\|A_t-A_0\|\le CM_4/m`$ and $`\|q_t-q_0\|\le CM_4/m`$ uniformly in $`t\ge0`$.

Now set $`p=q_0 A_0^{-1}`$, so that $`pA_0=q_0`$ and $`\|p\|\le C M_2`$. Along the flow,
``` math
\frac{d}{dt}\big(Y(t)-p\,r(t)\big)=-(q_t-pA_t)r(t)=-\big((q_t-q_0)-p(A_t-A_0)\big)r(t).
```
Integrating from $`0`$ to $`t`$ (or $`\infty`$) and comparing $`r(t)`$ with $`-e^{-tA_0}y`$ by variation of constants bounds $`|Y(t)-\Phi_t(A_0,q_0)|`$ by $`C(1+\|p\|)(\|A_t-A_0\|+\|q_t-q_0\|)\int_0^\infty\|r\|_N\,ds\le C'(1+M_2)M_4/m`$. <span class="qed">□</span>

<a id="smooth-proof--prop-smooth-bias"></a>

**Proposition 4.3 (Static Taylor cancellation, conditional endpoint bias, and exponential-window law).** Under the hypotheses of Lemma 4.1, there exist constants $`b,c,C>0`$ independent of width and time such that:

1.  for all sufficiently large even $`m`$, $`|c_N(\infty)-s_{m\mid G_m}(\infty)|\le C/m`$;
2.  for every positive even $`m=2L`$ and every deterministic $`0\le T\le e^{cm}`$, $`|S_m(T)|\le C/m`$. [Static Taylor estimate](../formal/SmoothStaticTaylor.lean#L469-L616) · [Population slope](../formal/SmoothPopulationSlope.lean#L215-L295) · [Two-rate expectation](../formal/SmoothGoodMean.lean#L99-L130) · [Energy estimate](../formal/SmoothEnergy.lean#L340-L467) · [Finite-time law](../formal/SmoothBiasTheorem.lean#L38-L175)

*Proof.* Write $`\Delta=(A_0-A^*,q_0-q^*)`$. Because $`(A_0,q_0)`$ is the average of $`L`$ independent Gaussian pair atoms, $`\mathbb E[\Delta]=0`$ and $`\mathbb E[\|\Delta\|^2]\le C/L`$. Expanding $`\Phi_t(A_0,q_0)`$ about $`(A^*,q^*)`$ on $`G_m`$ (using the resolvent identity at $`t=\infty`$ and iterated variation of constants at finite $`t`$) gives
``` math
\Phi_t(A_0,q_0)-\Phi_t(A^*,q^*)=\mathcal L_t(\Delta)+R_t(\Delta),
\qquad |R_t(\Delta)|\le C\|\Delta\|^2,
```
where $`\mathcal L_t`$ is a bounded linear functional independent of the draw. Since $`\mathbb E[\mathcal L_t(\Delta)]=0`$, Cauchy–Schwarz on $`G_m^c`$ yields
``` math
\big|\mathbb E[\mathcal L_t(\Delta)\mathbf 1_{G_m}]\big|=\big|\mathbb E[\mathcal L_t(\Delta)\mathbf 1_{G_m^c}]\big|\le C L^{-1/2}\Pr(G_m^c)^{1/2}\le C' e^{-bm/2}.
```
Combining this with $`\mathbb E[|R_t(\Delta)|\mathbf 1_{G_m}]\le C/L`$ and Lemma 4.2 (using uniform Gaussian moment bounds for $`\mathbb E[(1+M_2)M_4]`$) bounds $`|\mathbb E[(Y(t)-\Phi_t(A^*,q^*))\mathbf 1_{G_m}]|`$ by $`C/m`$ at each rate. By rotational invariance, $`\Phi_t(A^*,q^*)`$ depends on $`y`$ only through $`Q_Ny=1`$, so taking $`N^2`$ times the slow-minus-fast difference and dividing by $`\Pr(G_m)\ge1/2`$ at $`t=\infty`$ proves (1).

For (2), note that $`\frac{d}{dt}\mathcal L(\theta(t))=-\sum_k(\dot a_k^2+\|\dot w_k\|_2^2/\tau)`$ and $`\mathcal L(\theta(0))=\|y\|_N^2/2`$ is deterministic. By Cauchy–Schwarz, Euclidean parameter displacement over $`[0,T]`$ is bounded by $`C\sqrt T`$, which together with the first-derivative bound and Gaussian moments gives an all-seed $`L^2`$ bound $`\mathbb E[(D_m(T)-c_N(T))^2]^{1/2}\le C(1+T)`$. Cauchy–Schwarz on $`G_m^c`$ then bounds the omitted expectation by $`C(1+T)e^{-bm/2}\le C'/m`$ uniformly for $`0\le T\le e^{bm/4}`$. Adjusting $`C`$ to cover the finitely many smaller widths $`L\ge1`$ establishes (2). <span class="qed">□</span>

<a id="smooth-proof--prop-strata-length"></a>

**Proposition 4.4 (Universal polynomial length bounds and unconditional frozen-ReLU endpoint law).** Fix $`N\ge1`$, $`y\in\mathbb R^N`$, and $`\tau>0`$. For either the globally frozen or live ReLU model, put $`B=1+m+\|\theta(0)\|_\infty`$ and $`\|v\|_\tau^2=\sum_k(v_{a_k}^2+\|v_{w_k}\|_2^2/\tau)`$.

1.  There exists $`C=C(N,y,\tau)>0`$ independent of width $`m`$ and initial state $`\theta(0)`$ such that every global Clarke trajectory satisfies $`\int_0^\infty\|\dot\theta(t)\|_\tau\,dt\le CB^{18}`$, converges in parameter space to a finite limit $`\theta(\infty)`$ with $`\|\theta(\infty)\|_\infty\le CB^{18}`$, and has circle readout converging to $`Y(\infty)`$ with $`|Y(\infty)|\le CB^{37}`$.
2.  When $`N\ge3`$ is odd and $`Q_Ny=1`$, the globally frozen ReLU model satisfies the unconditional endpoint law $`|S_m(\infty)|\le C/m`$ for every positive even width $`m=2L`$. [Physical tangent equations](../formal/StrataDynamics.lean#L700-L740) · [Circle patterns](../formal/StrataPalette.lean#L428-L454) · [Amplitude separation](../formal/StrataGap.lean#L62-L149) · [Finite levels and gradient bound](../formal/StrataProjection.lean#L469-L547) · [Integration against loss decrease](../formal/StrataLength.lean#L256-L364) · [Physical length and endpoint](../formal/StrataEndpoint.lean#L485-L511) · [Frozen endpoint moments](../formal/FrozenEndpointMoment.lean#L188-L267)

*Proof.* Rescale $`v_j=w_j/\sqrt\tau`$ and write $`\nu=\big(\sum_j(\dot a_j^2+\|\dot v_j\|_2^2)\big)^{1/2}`$, so that $`\ell=\|r\|_2^2/(2N)`$ satisfies $`-\dot\ell=\nu^2`$ almost everywhere. Partition hidden vectors by their sign-and-zero pattern on the training grid (at most $`G\le 4N+1`$ strata: sectors, rays, and origin; for frozen training, the initial mask with full-plane tangent space). Because an absolutely continuous scalar projection has zero derivative almost everywhere on its zero set, the hidden velocity is tangent to its current stratum almost everywhere. Letting $`U_g`$ have orthonormal columns spanning the stratum tangent space, $`b_j=U_g^\top v_j`$, and $`B_g`$ map $`b_j`$ to the active grid projections of $`\sqrt\tau U_g b_j`$, one obtains almost everywhere
``` math
\dot a_j=-\frac{\langle B_g b_j,r\rangle}{N\sqrt m},
\qquad U_g^\top\dot v_j=-\frac{a_j B_g^\top r}{N\sqrt m},
```
preserving the balance invariant $`a_j^2-\|v_j\|_2^2`$.

Define $`A_g=(\sum_{j\in g}a_j^2)^{1/2}`$ and $`F_g=B_g\sum_{j\in g}a_j b_j/\sqrt m`$. The group equations imply $`A_g\|B_g^\top r\|_2\le N\sqrt m\,\nu`$ and $`|\langle r,F_g\rangle|\le NA_g\nu`$, while balance bounds $`\|F_g\|_2\le M A_g`$ whenever $`A_g\le1`$ with $`M\le CB^2`$. For $`0<\nu<1`$, dividing $`[1/4,3/8]`$ into $`G+1`$ subintervals of width $`d=1/[8(G+1)]`$ yields an exponent $`p`$ separating all strata into *strong* groups ($`A_g\ge\nu^p`$) and *weak* groups ($`A_g\le\nu^{p+d}`$). Let $`S`$ be the sum of the ranges of $`B_g`$ over strong groups and set $`r_*=-P_{S^\perp}y`$ (ranging over finitely many possible subspaces $`S`$). Then $`\|P_S r\|_2\le C\nu^{1-p}`$, weak groups with $`B_g^\top r_*\ne0`$ satisfy $`A_g=O(\nu)`$ below a small-speed cutoff $`\delta`$, and the remaining weak outputs are orthogonal to $`r_*`$. Expanding $`e=r-r_*=P_S r+P_{S^\perp}W`$ yields the Łojasiewicz-type level inequality
``` math
\Big|\ell-\frac{\|r_*\|_2^2}{2N}\Big|\le K\nu^{1+d}
```
whenever $`\nu\le\delta`$. Tracking polynomial powers of $`B`$ gives $`\mathcal L(\theta(0))\le CB^6`$, $`\delta^{-1}\le CB^8`$, and $`K^{1/(1+d)}\le CB^{12}`$. Integrating $`\nu\,dt=-d\ell/\nu`$ against the finitely many critical levels (integrable since $`1/(1+d)<1`$) and using $`\ell(0)/\delta`$ on $`\{\nu>\delta\}`$ bounds the total length by $`CB^{18}`$. Since the network output is quadratic in $`\theta`$ and $`m\le B`$, we obtain $`|Y(\infty)|\le CB^{37}`$, proving (1).

For (2), Gaussian moments of $`B^{37}`$ bound the frozen endpoint error in $`L^2`$ by $`C L^{38}`$. Since $`\Pr(G_m^c)\le 4N^2e^{-bm}`$, Cauchy–Schwarz on $`G_m^c`$ adds at most $`C L^{38}e^{-bm/2}=O(1/m)`$ to the restricted bound of Proposition 4.3, yielding $`|S_m(\infty)|\le C/m`$ for all $`L\ge1`$. <span class="qed">□</span>

<a id="smooth-proof--prop-counterexample"></a>

**Proposition 4.5 (Nonintegrable infinite-time contrast for a bounded smooth activation).** On $`N=3`$ with $`y_i=1+\cos(2\pi i/3)`$, there exists $`\sigma\in C^\infty(\mathbb R)`$ with all derivatives uniformly bounded and strictly positive-definite population Grams at $`\tau\in\{1/2,2\}`$ such that for every integer $`b\ge8`$ (width $`m=6b`$), there is a measurable event $`E_b`$ of Gaussian draws on which both rates converge and interpolate, yet
``` math
\mathbb E\big[(D_{6b}(\infty))_+\,\mathbf 1_{E_b}\big]=+\infty,
```
and in particular $`D_{6b}(\infty)`$ is not integrable. [Activation](../formal/ActivationBands.lean#L28-L297) · [Gram witness](../formal/CounterPopulationGram.lean#L149-L167) · [Radial estimate](../formal/CounterRadialDrop.lean#L68-L100) · [Signed Gaussian endpoint](../formal/SmoothCounterexampleLink.lean#L219-L317)

*Proof.* Construct $`\sigma(u)=\psi_0(u)+\sum_{k=0}^\infty \psi_k(u)`$ from a central smooth bump $`\psi_0`$ of positive mass and disjoint smooth bands $`\psi_k`$ centered at $`R_k=1000\cdot 10^k`$, where $`\psi_k`$ is affine near $`R_k`$ with height $`\delta_k=e^{-R_k^4}`$ and slope $`\delta_k^3`$, multiplied by fixed smooth cutoffs so that $`\sup_u|\sigma^{(n)}(u)|<\infty`$ for every $`n\ge0`$. Open sets of hidden vectors activating $`\psi_0`$ at only one of the three grid nodes have positive Gaussian probability and certify strict positive definiteness of $`A^*`$ at both rates.

At width $`m=6b`$ ($`b\ge8`$), assign $`b`$ mirrored pairs to each grid node and let $`E_b=\bigcup_{k=0}^\infty B_{b,k}`$ where the disjoint Gaussian box $`B_{b,k}`$ places the hidden vectors of node $`i`$’s group near $`R_k x_i`$ and keeps initial readout weights bounded. On $`B_{b,k}`$ the three groups decouple, stay inside their affine bands for all $`t\ge0`$, and converge to interpolating endpoints whose readout weights reach scale $`\delta_k^{-1}`$ while the fast rate ($`\tau=2`$) pushes the hidden radius strictly farther than the slow rate ($`\tau=1/2`$) by an amount bounded below at fixed $`b`$. Because the angular pushforward density of $`w\cdot x(u)`$ at radius $`\rho`$ is $`(\pi\sqrt{\rho^2-u^2})^{-1}`$, which decreases in $`\rho`$, the circle average of $`\psi_0`$ and earlier bumps decreases strictly with $`\rho`$, while the current band perturbs the radial derivative by only $`O(\delta_k)`$. Accounting for terminal readout differences yields $`D_{6b}(\infty)\ge c_b/(\delta_k R_k^2)`$ on $`B_{b,k}`$, while $`\Pr(B_{b,k})\ge c_b' e^{-C_b R_k^2}`$. Since $`\delta_k^{-1}=e^{R_k^4}`$ dominates $`e^{C_b R_k^2}`$, summing over $`k`$ yields $`\mathbb E[(D_{6b}(\infty))_+\mathbf 1_{E_b}]=+\infty`$. <span class="qed">□</span>

*Proof of Theorem 1.* Part (1) follows from Lemma 4.1 and Proposition 4.3 (with global existence of measurable ODE flows given by Picard–Lindelöf continuation on the smooth vector field). Part (2) follows from Proposition 4.3 and Proposition 4.4(2). Part (3) is Proposition 4.4(1). Part (4) is Proposition 4.5, whose activation satisfies all hypotheses of part (1). <span class="qed">□</span>

<a id="relu-proof"></a>

## Proofs of Theorems 2 and 3: Moving ReLU gates

Throughout this section fix an odd integer $`N\ge3`$, target $`y_i=1+\beta\cos(2\pi i/N)`$ with $`\beta\in\{0,1\}`$, hidden rate $`\tau\in\{1/2,2\}`$, total physical width $`m=2L`$, and $`\epsilon=m^{-1/2}`$. For any measurable global Clarke selection, there exists a jointly measurable representative of the admissible gates $`g_{i,k}(t)\in\partial[w_k(t)\cdot x_i]_+`$ appearing in both Jacobians of the empirical Gram $`A_t`$ and angular row $`q_t`$, so $`\dot r=-A_t r`$ and $`\dot Y=-q_t r`$ hold almost everywhere. Write $`\lambda_{0,N},\lambda_{1,N}`$ for the constant and first-cosine eigenvalues of $`A^*`$, $`r^*(t)=-e^{-tA^*}y`$, $`b_{\tau,N}=(2+\tau)/(\pi^2\lambda_{0,N})`$, and $`p=b_{\tau,N}\mathbf 1^\top/N`$, so that $`q^*=pA^*`$ and $`py=b_{\tau,N}`$.

<a id="relu-proof--localization-centering-and-single-face-reduction"></a>

### Localization, centering, and single-face reduction

<a id="relu-proof--lem-relu-tracking"></a>

**Lemma 5.1 (High-probability localization, residual tracking, and static centering).** Set $`R_j=(a_j^2+\|w_j\|_2^2)^{1/2}`$ and define the initial near-face strip $`E_i=\{|w\cdot x_i|\le C_N\epsilon R\}`$. There exists a contraction rate $`\gamma_N>0`$ common to both copies such that for every fixed $`D>0`$ and sufficiently large $`L`$, there is a measurable localization event $`\Omega_L`$ with $`\Pr(\Omega_L^c)=O_D(m^{-D})`$ on which, for every measurable global Clarke selection:

1.  $`\|A_t-A_0\|\le C_N\epsilon`$, $`\|r(t)\|_N\le\|y\|_N e^{-\gamma_N t}`$, and every neuron displacement is at most $`C_N\epsilon R_j`$ for all $`t\ge0`$ (hence a gate at $`x_i`$ can change only for draws in $`E_i`$);
2.  with $`O(\epsilon)`$ initial Gram tolerance at fixed confidence, $`\|r-r^*\|_\infty+\|\dot r-\dot r^*\|_{L^\infty}=O_p(\epsilon)`$;
3.  setting $`p_m=q_0 A_0^{-1}`$, $`Z_m=p_m y`$, $`\delta q_t=q_t-q_0`$, and $`\delta A_t=A_t-A_0`$, one has on $`\Omega_L`$
    ``` math
    Y(T)-Z_m=p_m r(T)-\int_0^T(\delta q_t-p_m\delta A_t)r(t)\,dt,
    \quad \big|\mathbb E[(Z_m-py)\mathbf 1_{\Omega_L}]\big|=O_N(1/m).
    ```
    [Localization and residual tracking](../formal/ReLUUniformTracking.lean#L46-L103) · [Static centering](../formal/ReLUStaticCentering.lean#L80-L126)

*Proof.* Because $`N`$ is odd, distinct grid nodes have distinct boundary lines $`w\cdot x_i=0`$; crossing one boundary jumps a linear combination of hidden tangent features by its $`i`$th coefficient times $`x_i`$, forcing the population Gram $`A^*`$ to have a strict spectral gap $`\gamma_N>0`$. For a standard 3D Gaussian $`(a,w)`$, direction is uniform and independent of $`R`$, so $`\mathbb E[R^{2k}\mathbf 1_{|w\cdot x_i|\le\rho R}]=\rho\,\mathbb E[R^{2k}]`$ for $`0\le\rho\le1`$. Concentration of the $`L`$ independent pair draws controls total sample energy, strip energy in every $`E_i`$, and initial Gram error (to tolerance $`O(m^{-1/4})`$) outside an event of probability $`O_D(m^{-D})`$. While $`\int_0^t\|r\|_N\,ds`$ remains bounded, Gronwall’s inequality bounds each neuron’s displacement by $`C_N\epsilon R_j`$, confining gate switches to $`E_i`$ and perturbing $`A_t`$ from $`A_0`$ by at most $`C_N\epsilon`$. This preserves the spectral gap of $`A_t`$ for all $`t\ge0`$ and gives $`\|r(t)\|_N\le\|y\|_N e^{-\gamma_N t}`$, closing the bootstrap and proving (1) and (2).

Integrating $`\dot Y-p_m\dot r=-(\delta q_t-p_m\delta A_t)r(t)`$ from $`0`$ to $`T`$ yields the identity in (3). Expanding $`p_m-p=(q_0-pA_0)(A^*)^{-1}+(q_0-pA_0)(A_0^{-1}-(A^*)^{-1})`$, the linear term has exact mean zero because $`q^*=pA^*`$, while on $`\Omega_L`$ the empirical inverse is bounded and both $`q_0-q^*`$ and $`A_0-A^*`$ have $`L^2`$ norm $`O(m^{-1/2})`$. Hence $`\mathbb E[(Z_m-py)\mathbf 1_{\Omega_L}]=O_N(1/m)`$. <span class="qed">□</span>

<a id="relu-proof--lem-relu-bulk"></a>

**Lemma 5.2 (Bulk cancellation, angular-row vanishing, and single-face reduction).** Fix $`T\ge0`$. On $`\Omega_L`$, replacing $`(p_m,r)`$ by $`(p,r^*)`$ in $`\int_0^T(\delta q_t-p_m\delta A_t)r(t)\,dt`$ changes the restricted expectation by $`o(\epsilon)`$. Moreover:

1.  the moving angular-row contribution satisfies $`\mathbb E\big[\big|\int_0^T\delta q_t r^*(t)\,dt\big|\mathbf 1_{\Omega_L}\big]=o(\epsilon)`$;
2.  pairs starting in two distinct strips $`E_i\cap E_l`$ ($`i\ne l`$) have weighted mass $`O_N(\epsilon^2)`$, and off-strip pairs plus readout-squared variations in the hidden Gram contribute $`o(\epsilon)`$ in restricted mean.

Consequently, up to $`o(\epsilon)`$ in restricted mean on $`[0,T]`$, the drift integral reduces to single-face changes of the hidden-layer gate in $`\delta A_t`$ multiplied by initial squared readouts. [Two-face estimate](../formal/ReLUBulkExpectation.lean#L85-L134) · [Angular-row cancellation](../formal/ReLURadialMean.lean#L74-L231)

*Proof.* Because $`Q[a_j(w_j\cdot x)_+]=a_j\|w_j\|_2/\pi`$ has hidden derivative proportional to $`w_j/\|w_j\|_2`$, the scaled increment $`\delta q_t/\epsilon`$ is dominated by the empirical average of $`C_N(R^2+R^3/\|w\|_2)`$ over initial pairs. Since the planar Gaussian radial density vanishes linearly at $`\|w\|_2=0`$, $`R^3/\|w\|_2`$ has uniformly bounded $`L^{p'}`$ moments for every $`1\le p'<2`$, controlling both small hidden radii and large initial parameters. Away from the strips and origin, mirrored parity cancels all first-order terms in the readout Gram, fixed-gate hidden Gram, and angular row; across a marked face the numerator $`\tau a^2[w\cdot x_i]_+/(\pi\|w\|_2)`$ vanishes on the face and is controlled by the radial majorant, giving (1). Finally, two distinct normals $`x_i,x_l`$ span $`\mathbb R^2`$, so $`E_i\cap E_l`$ forces $`\|w\|_2\le C_N\epsilon|a|`$, giving mass $`O_N(\epsilon^2)`$, while multiplying a changed gate by $`\Delta(a^2)`$ costs one factor of $`\epsilon`$ from displacement and another from the strip, proving (2). <span class="qed">□</span>

<a id="relu-proof--lem-normal-primitive"></a>

**Lemma 5.3 (Scalar normal reduction and time-integrated gate-modulus identity).** Fix a training face $`w\cdot x_i=0`$ with either tangential orientation, drives $`u,s`$ as in Definition 2.3, and rescaled normal coordinate $`z=(w\cdot x_i)/(\epsilon\tau|a|)`$.

1.  For any admissible two-branch scalar characteristic pair $`(X_+,X_-)`$ with gates $`(g_+,g_-)`$ starting at $`z`$ and $`h=\mathbf 1_{\{z>0\}}`$, one has the exact identity
    ``` math
    \begin{aligned}
    \int_0^T\Big[\big(\tfrac{s}{2}-u\big)(g_++g_--2h)-s(g_+^2+g_-^2-2h)\Big]\,dt
    &=(2h-1)\int_0^T(u+s h)\,dt \\
    &\quad-\tfrac12\big(|X_+(T)|-|X_-(T)|\big).
    \end{aligned}
    ```
2.  On every nonresonant face (every face except the resonant slow three-node mixed face), for almost every fixed initial mark, the physical normal trajectories converge uniformly to $`(X_+,X_-)`$ on $`[0,T]`$ along $`\Omega_L`$, and their terminal moduli $`|X_\pm(T)|`$ agree with the deterministic scalar face history. [Time-integrated gate identity](../formal/ReLUCanonicalPrimitive.lean#L96-L133)

*Proof.* Because $`g_\pm\dot X_\pm=\frac{d}{dt}[X_\pm]_+`$ almost everywhere, $`\dot X_\pm=\pm(u+sg_\pm)`$, and $`|X|=2[X]_+-X`$, eliminating $`g_\pm^2`$ via $`sg_\pm^2=\pm g_\pm\dot X_\pm-ug_\pm`$ and integrating from $`0`$ to $`T`$ produces (1) directly (with the diagonal and off-diagonal hidden-Gram contractions matching $`(s/2-u)D_1-sD_2`$ because the active neighboring projections onto $`x_i`$ sum to $`-1/2`$ by polygon reflection).

On $`[0,T]`$, the one-sided velocities $`u`$ and $`u+s`$ are linear combinations of $`e^{-\lambda_{0,N}t}`$ and $`e^{-\lambda_{1,N}t}`$, each changing sign at most once, partitioning $`[0,T]`$ into at most three intervals of fixed sign configuration. On through-flow, inward (capturing), and outward intervals, direct integration of the one-sided bounds yields stability of crossing times, capture, and side retention under uniform $`o(1)`$ velocity errors for every label outside the null set of grazing labels that hit zero exactly at a sign reversal. This proves (2) on all nonresonant faces. <span class="qed">□</span>

<a id="relu-proof--resonant-three-node-release-and-infinite-time-endpoint-limit"></a>

### Resonant three-node release and infinite-time endpoint limit

<a id="relu-proof--prop-n3-release"></a>

**Proposition 5.4 (Erlang small-ball anticoncentration and physical root separation on three nodes).** Consider the mixed target on $`N=3`$ at the slow rate $`\tau=1/2`$, where $`a_0=\lambda_{0,3}>a_1=\lambda_{1,3}`$, the two reflected nodes $`i,l\in\{1,2\}`$ share population residual $`R_*(t)=-e^{-a_0t}+e^{-a_1t}/2`$, and $`R_*`$ has a simple zero at $`t_*=\log(2)/(a_0-a_1)`$. Set $`v=e_1-e_2`$.

1.  Decomposing $`v^\top r(t_*)/\epsilon=\Xi_L+E_L`$, where $`\Xi_L`$ is the static initial-Gram fluctuation tested against $`e^{-a_1(t_*-t)}v`$ and $`r^*(t)`$, one has $`E_L\to0`$ in probability for every measurable selection, and
    ``` math
    \Pr(|\Xi_L|\le\delta)\le C\delta+2e^{-L/288}\qquad(\forall\,\delta>0).
    ```
2.  There exists a single measurable event of probability tending to $`1`$ on which the physical residuals $`r_1,r_2`$ are strictly increasing near $`t_*`$ and have distinct roots within $`O_p(\epsilon)`$ of $`t_*`$. Consequently, for almost every label in the trapped interval, the captured negative-readout branch exits immediately between the two roots and has unique limiting modulus $`|X_-(T)|=\int_{t_*}^T R_*(t)\,dt/6`$ for all $`T>t_*`$, independent of the exit side. [Conditional small-ball bound](../formal/ReLUResonanceProbability.lean#L93-L176) · [Physical root separation](../formal/ReLUThreeFluctuation.lean#L23-L42) · [Outgoing modulus](../formal/ReLUTrappedModulus.lean#L55-L90)

*Proof.* In $`E_L`$, the moving-Gram term tested against the smooth weight $`e^{-a_1(t_*-t)}v`$ reduces on each branch to changes in position and positive part of position; integrating by parts transfers the derivative to the smooth weight without dividing by $`s`$, and reflection exchanging nodes $`1`$ and $`2`$ preserves the Gaussian layer limit while reversing $`v`$, forcing $`E_L\to0`$ in probability.

For $`\Xi_L`$, consider the hidden-weight sector where node $`1`$ is the unique active node (Gaussian angular mass $`1/6`$). Outside an event of probability at most $`2e^{-L/288}`$, at least $`L/12`$ draws fall in this sector. Conditioning on all hidden weights and on readouts outside an even subset of size $`\asymp L`$ in this sector, each remaining readout square enters $`\Xi_L`$ with common nonzero coefficient proportional to $`-\frac{\tau}{3L\epsilon}\int_0^{t_*}e^{-a_1(t_*-t)}R_*(t)\,dt>0`$ of order $`L^{-1/2}`$. Because the sum of two independent standard normal squares is $`\mathrm{Exp}(1/2)`$, pairing these readouts produces an Erlang sum with conditional density $`O(L^{-1/2})`$, so the scaled sum has bounded conditional density $`O(1)`$. Averaging yields $`\Pr(|\Xi_L|\le\delta)\le C\delta+2e^{-L/288}`$, proving (1).

By Lemma 5.1(2), both exact residuals are strictly increasing on a neighborhood of $`t_*`$ with probability tending to $`1`$, each possessing a unique root within $`O_p(\epsilon)`$ of $`t_*`$. Coincident roots force $`(r_1-r_2)(t_*)/\epsilon`$ into a shrinking interval because $`\frac{d}{dt}(r_1-r_2)=O_p(\epsilon)`$ near $`t_*`$; by (1), this occurs with vanishing probability. For any label strictly inside the initial trapped interval, the physical branch hits zero before the first root; between the two distinct roots both one-sided fields share the same strict sign, pushing the particle off the face before the second root, after which the outward field carries it monotonically with limiting modulus $`\int_{t_*}^T R_*(t)\,dt/6`$ regardless of exit side. <span class="qed">□</span>

<a id="relu-proof--prop-endpoint-limit"></a>

**Proposition 5.5 (Gaussian layer limit and passage to the infinite-time endpoint).** For every odd $`N\ge3`$, target $`y_i=1+\beta\cos u_i`$ ($`\beta\in\{0,1\}`$), and every sequence of measurable selections of global Clarke flows,
``` math
\lim_{L\to\infty}\sqrt{2L}\,S_{2L}(\infty)=C_{2,N}-C_{1/2,N}=\kappa_{\mathrm{mir}}^h(N),
```
where $`C_{\tau,N}`$ is the face integral of Definition 2.3. [Measured node limit](../formal/ReLUNodeLimit.lean#L40-L55) · [Unconditional endpoint law](../formal/HeadlineReLUComplete.lean#L19-L64)

*Proof.* Fix a finite horizon $`T\ge0`$. At each face, introduce coordinates $`(a,b_0,v_0)`$ with tangential coordinate $`b_0`$ and rescaled normal coordinate $`v_0=(w\cdot x_i)/\epsilon`$, so the empirical measure has density $`\varphi(\epsilon v_0)\,dv_0`$ times standard Gaussian laws in $`(a,b_0)`$. On compact regions, $`\varphi(\epsilon v_0)\to\varphi(0)`$, Lemmas 5.1–5.3 and Proposition 5.4 identify the score limit for almost every mark (uniformly over retained draws), and Cauchy–Schwarz absorbs the vanishing excluded-root event. In the tails, strip membership forces $`|v_0|\le C_N(1+|a|+|b_0|)`$ while the score is bounded by $`C_{N,T}(1+|a|+|b_0|)^2`$, leaving a finite Gaussian third-moment majorant. Changing variables $`v_0=\tau|a|z`$ with pair weight $`\tau a^2/2`$ and using $`\varphi(0)\mathbb E|a|^3/2=1/\pi`$ produces the prefactor $`\tau^2/(2\pi)`$ per orientation, so the scaled finite-horizon drift converges to the $`T`$-truncated version of $`C_{2,N}-C_{1/2,N}`$.

To remove the horizon $`T`$, note that on $`\Omega_L`$ exponential residual decay $`\|r(t)\|_N\le\|y\|_N e^{-\gamma_N t}`$ and the radial majorant bound the tail beyond $`T`$ by $`C_N e^{-\gamma_N T}`$ uniformly in $`L`$. On $`\Omega_L^c`$, Proposition 4.4(1) yields an all-seed $`L^2`$ contrast bound of $`O(L^{38})`$; choosing $`D=80`$ in Lemma 5.1 makes $`\sqrt{2L}\,\mathbb E[|D_{2L}(\infty)-c_N(\infty)|\mathbf 1_{\Omega_L^c}]\le C L^{38.5-40}\to0`$. Letting $`L\to\infty`$ first and then $`T\to\infty`$ gives $`\sqrt{2L}\,S_{2L}(\infty)\to C_{2,N}-C_{1/2,N}`$. <span class="qed">□</span>

<a id="relu-proof--evaluation-of-the-two-targets-and-large-grid-limits"></a>

### Evaluation of the two targets and large-grid limits

<a id="relu-proof--prop-const-target"></a>

**Proposition 5.6 (Constant-target pure sliding, exact formula, and large-grid limit).** For the constant target $`y_j=1`$ on any odd $`N\ge3`$ and either rate $`\tau\in\{1/2,2\}`$ with $`a=\lambda_{0,N}(\tau)`$ and $`Q_N^{\mathrm{clock}}(t)=(1-e^{-at})/(Na)`$:

1.  Admissible scalar characteristic pairs exist, and for every admissible pair one has for almost every $`t>0`$:
    ``` math
    D_1(t)=0,\qquad D_2(t)=-\frac{Q_N^{\mathrm{clock}}(t)}{4}=-\frac{1-e^{-at}}{4Na}<0.
    ```
2.  The single-rate coefficient equals
    ``` math
    C_{\tau,N}=\frac{\tau^2 b_{\tau,N}}{8\pi a^2}=\frac{\tau^2 k_0(\tau)}{8\pi a^3},
    \qquad k_0(\tau)=\frac{2+\tau}{\pi^2},
    ```
    and the paired coefficient satisfies $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)=C_{2,N}-C_{1/2,N}>0`$ for every odd $`N\ge3`$.
3.  As $`N\to\infty`$, $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)\to\frac{21\pi^3}{800}\in(0.81391476285786,0.81391476285788)`$ and $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)/N\to0`$. [Physical face sum](../formal/KappaConstLimit.lean#L245-L264) · [Discrete rate comparison](../formal/KappaPositive.lean#L135-L147) · [Constant-target limits](../formal/KappaConstLimit.lean#L316-L330)

*Proof.* For $`y\equiv1`$, every node has residual $`r_i^*(t)=-e^{-at}`$, so $`s(t)=e^{-at}/N`$ and $`u(t)=-s(t)/2`$. In the sliding clock $`q=Q_N^{\mathrm{clock}}(t)=\int_0^t s(v)\,dv`$, the inward branch has speeds $`+1/2`$ on $`\{z<0\}`$ and $`-1/2`$ on $`\{z>0\}`$, capturing precisely $`[-q/2,q/2]`$ by clock time $`q`$ with sliding gate $`g_-=1/2`$ (the unique value giving $`-s/2+sg_-=0`$), while the outward branch preserves its initial binary gate almost everywhere. On $`[-q/2,0]`$ the linear gate jumps by $`+1/2`$ and on $`(0,q/2]`$ by $`-1/2`$, so $`D_1(t)=0`$; the squared gate jumps by $`+1/4`$ and $`-3/4`$, giving $`D_2(t)=-q/4<0`$ almost everywhere and proving (1).

Integrating $`-s(t)D_2(t)=s(t)Q_N^{\mathrm{clock}}(t)/4`$ over $`(0,\infty)`$ gives $`(Q_N^{\mathrm{clock}}(\infty))^2/8=1/(8N^2a^2)`$ per oriented face. Summing over $`2N`$ oriented faces and multiplying by $`N b_{\tau,N}\tau^2/(2\pi)`$ gives $`C_{\tau,N}=\tau^2 k_0(\tau)/(8\pi a^3)`$. Bounding the even-frequency alias series of Proposition 3.1 gives $`\lambda_{0,N}(2)\le\frac52\lambda_{0,N}(1/2)`$; since $`\tau^2 k_0(\tau)`$ grows by $`128/5>(5/2)^3`$ between $`\tau=1/2`$ and $`\tau=2`$, we get $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)>0`$ for every odd $`N\ge3`$, proving (2). As $`N\to\infty`$, $`a\to k_0(\tau)`$, so $`C_{2,N}\to\pi^3/32`$ and $`C_{1/2,N}\to\pi^3/200`$, whose difference is $`21\pi^3/800`$, giving (3). <span class="qed">□</span>

<a id="relu-proof--prop-mixed-target"></a>

**Proposition 5.7 (Mixed-target face geometry, strict positivity, and continuum limit).** For the mixed target $`y_j=1+\cos u_j`$:

1.  On every odd grid $`N\ge3`$, $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)>0`$.
2.  Along odd integers $`N\to\infty`$,
    ``` math
    \frac{\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)}{N}\longrightarrow L_{\mathrm{mix}}
    =\frac{128}{96+9\pi^2}-\frac{32}{120+9\pi^2}
    \;\in\;(0.53930430860,\,0.53930430862).
    ```
    [Half-polygon sums](../formal/FaceGeometry.lean#L29-L66) · [Regular value and travel bound](../formal/KappaLargeGrid.lean#L208-L214) · [Weighted face error](../formal/KappaFaceBounds.lean#L84-L142) · [Signed grid sum](../formal/GridMixedSign.lean#L70-L88) · [Finite-grid margin](../formal/FiniteKappaRange.lean#L76-L78) · [Three-node transport](../formal/N3KappaTransport.lean#L30-L32) · [Five-node sign](../formal/N5KappaPositive.lean#L156-L167) · [Finite-grid error](../formal/KappaGridLimit.lean#L84-L97) · [Certified enclosure](../formal/KappaPositive.lean#L102-L117)

*Proof.* Write $`c_i=\cos u_i`$, $`a=\lambda_{0,N}(\tau)`$, $`b=\lambda_{1,N}(\tau)`$, and $`N s(t)=e^{-at}+c_i e^{-bt}`$. Evaluating the exact active half-polygon trigonometric sums ($`\sum\cos\theta=-1/2`$, $`\sum\cos^2\theta=(N-2)/4`$, $`\sum\sin\theta\cos\theta=\mp\tan(\pi/N)/4`$) yields the centered velocity
``` math
U_i(t)=u(t)+\tfrac12 s(t)=e^{-bt}C_i,
\qquad C_i=\tfrac14\big[c_i\pm N^{-1}\tan(\pi/N)\sin u_i\big],
```
with one-sided velocities $`U_i\pm s/2`$. When $`a\ge b`$ and $`M_i=\max(|c_i|,|1+c_i|)`$, we have $`N|s|\le M_i e^{-bt}`$. Whenever $`|C_i|>M_i/(2N)`$, both branches cross at most once with binary gates ($`D_1=D_2=-\mathrm{sgn}(C_i)\int_0^t s`$), giving $`N`$ times the face integral as
``` math
V_i=|C_i|\big(H_\tau+c_i J_\tau\big),\qquad H_\tau=\frac{1}{b(a+b)},\qquad J_\tau=\frac{1}{2b^2}.
```
On faces where $`|C_i|\le M_i/(2N)`$, integrating the speed bound $`(|C_i|+M_i/(2N))e^{-bt}`$ bounds $`|D_1|`$ and $`D_1-D_2`$ (via $`0\le g(1-g)\le1/4`$) uniformly for every sliding history.

*Range $`N\ge99`$:* Set $`A_N=4b_{2,N}H_2-b_{1/2,N}H_{1/2}/4`$ and $`B_N=4b_{2,N}J_2-b_{1/2,N}J_{1/2}/4`$. Sampled-eigenvalue enclosures give $`A_N\ge10`$ and $`0\le B_N\le12`$, while the crossing and travel bounds place $`4b_{2,N}V_i^{\mathrm{fast}}-b_{1/2,N}V_i^{\mathrm{slow}}/4`$ within $`[80(1-c_i^2)+7]/N`$ of $`|c_i|(A_N+B_N c_i)/4`$. Summing over $`i`$ using $`\sum c_i=0`$ and $`\sum c_i^2=N/2`$ yields total error $`\le 47`$ per orientation, whereas $`|c|(A_N+B_Nc)\ge10c^2+B_Nc-3`$ gives leading sum $`\ge N/2>47`$, proving $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)>0`$ for all odd $`N\ge99`$.

*Range $`3\le N\le97`$:* For odd $`7\le N\le97`$, rational interval arithmetic encloses the discrete eigenvalues and oriented speeds at every node, certifying $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)/N>0.11684`$. For $`N=3`$, integrating the fast oblique crossing on $`[0,5]`$ and the two slow inward faces on $`[0,20]`$ with exponentially decaying tails (covering either exit side of the resonant face) proves $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(3)>0`$ (numerical quadrature yields $`1.304715`$). For $`N=5`$, integrating the two weak fast inward faces on $`[0,12]`$ and summing with the remaining faces proves $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(5)>0`$. This completes (1).

*Continuum limit:* Dividing the two oriented sums by $`2\pi N`$ places $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)/N`$ within $`47/(\pi N)`$ of $`\frac{1}{4\pi N}\sum_i|c_i|(A_N+B_Nc_i)`$. As $`N\to\infty`$, $`N^{-1}\sum_i|c_i|\to 2/\pi`$, $`N^{-1}\sum_i|c_i|c_i\to0`$, $`b_{\tau,N}\to1`$, $`a\to(2+\tau)/\pi^2`$, and $`b\to(1+\tau)/8`$ (Proposition 3.1). Each rate therefore contributes $`\tau^2/[2\pi^2 b(a+b)]`$, whose fast-minus-slow difference is
``` math
L_{\mathrm{mix}}=\frac{128}{96+9\pi^2}-\frac{32}{120+9\pi^2}
\;\in\;(0.53930430860,\,0.53930430862),
```
with the decimal enclosure certified from rational bounds on $`\pi`$. <span class="qed">□</span>

*Proof of Theorem 2.* Existence of measurable global Clarke selections follows from measurable selection on compact solution graphs, and all-seed readout convergence together with endpoint integrability follows from Proposition 4.4(1), proving part (1). For part (2), Proposition 5.5 establishes $`\lim_{L\to\infty}\sqrt{2L}\,S_{2L}(\infty)=\kappa_{\mathrm{mir}}^h(N)`$ for every sequence of measurable selections, while Propositions 5.6(2) and 5.7(1) prove $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)>0`$ and $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)>0`$ for every odd $`N\ge3`$. Multiplying by $`\sqrt{2L}\to+\infty`$ immediately yields $`(2L)\,S_{2L}(\infty)\to+\infty`$. [Measurable selection](../formal/ReLUClarkeExperiment.lean#L34-L53) · [All-seed endpoint](../formal/ReLUClarkeExperiment.lean#L55-L59) · [Integrable contrast](../formal/ReLUClarkeExperiment.lean#L61-L65) <span class="qed">□</span>

*Proof of Theorem 3.* Part (1) is Proposition 5.7(2), part (2) is Proposition 5.6(3), and part (3) is Proposition 5.6(1). <span class="qed">□</span>

## Empirical study

<a id="empirical-study--changing-which-gates-can-move"></a>

### Changing which gates can move

We compared inverse-width and inverse-square-root decay on grids of 3, 5 and 7 training points with the target $`y(u)=1+\cos u`$. For each draw we trained both hidden-layer rates and measured the difference $`D=N^2(Qf_{1/2}-Qf_2)`$ between their circle means. Each pair shared data and initial parameters. Total width increased fourfold at each step, from 512 to 524,288. Each activation has its own tangent-kernel reference $`c_N`$. We retain the sign of the difference from that reference, since an individual network can fall on either side even when its mean bias is small. [Population references](../experiments/notes/kernel-reference.md) · [Controlled slope estimates](../experiments/notes/inference.md)

The closest experimental comparison changes just one feature of mirrored ReLU training. In one run each neuron keeps its initial gate at every training and observation point. In the other run a neuron can change gates as its hidden vector rotates. Both runs update both layers, have initial output zero everywhere, and have the same empirical tangent kernel at initialization. With all gates frozen, a six-width fit of the signed shortfall to $`A m^{-\alpha}`$ gives $`\alpha=0.999,1.010,1.004`$ in increasing grid order. With live ReLU the corresponding exponents are $`0.464,0.481,0.464`$. The frozen runs used 256 independent families per grid, of which 24 also supplied the live runs. The frozen pointwise 95% intervals all contain one, consistent with the upper bound in [Theorem 1](#manuscript--theorem-1.-smooth-activations-and-globally-frozen-relu-gates), which also permits faster decay. The live intervals all contain the exponent one half from [Theorem 2](#manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates). [Frozen and live fits](../experiments/results/frozen-mirrored-trends.csv)

Where the gates are frozen also matters. We evaluated the *same* frozen training trajectories with a second observation rule, applying the ordinary ReLU at each query point. The training paths are identical in the two evaluations. The final circle predictions use different activation rules. For a single neuron the circle average of its hidden feature changes from the projection of its final hidden weight on the initial direction, divided by $`\pi`$, to the length of its final hidden weight divided by $`\pi`$. This change reverses the sign of the estimated shortfall on all three grids. The measured exponents range from 0.893 to 0.908. Global freezing in [Theorem 1](#manuscript--theorem-1.-smooth-activations-and-globally-frozen-relu-gates) specifies the observation rule as well as the training dynamics. [Matched readouts](../experiments/results/frozen-mirrored-summary.csv)

Replacing the activation gives a second comparison. We trained mirrored networks with three Softplus sharpnesses, exact GELU and squared ReLU. For each activation we fitted a common exponent on the four widest widths, allowing a different signed amplitude at each grid. The fitted exponents range from 0.975 for Softplus with sharpness 2 to 1.045 for sharpness 20. Each interval contains one. Squared ReLU, whose first derivative is continuous and whose second derivative jumps at zero, gives 1.010 \[0.995, 1.025\]. This extends the experimental comparison to a function outside the smooth hypotheses. Some smooth shortfalls are very close to zero. Independent additional training families in four cells and separate estimates of the empirical tangent-kernel contribution allow the signed fits to retain those cells. [Mirrored activation fits](../experiments/results/activation-family-mirrored.csv) · [Additional training families](../experiments/results/activation-flow-mirrored-holdout.csv)

LeakyReLU preserves a jump in the first derivative while allowing motion on both sides. We tested negative slopes $`0.1,0.25,0.5`$ under the original independent Gaussian initialization, 7,632 pairs of fully trained networks in total. Over the final fourfold width increase the nine estimated exponents lie between 0.468 and 0.493. Their pointwise intervals all contain one half. The size of the bias depends on more than the size of the derivative jump. At negative slope 0.5 the largest-width coefficient exceeds half the corresponding live ReLU coefficient by 0.822, 0.655 and 1.090 on the three grids, with all three paired intervals above zero. These measurements concern the tested widths and initialization. [Theorem 2](#manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates) concerns mirrored ReLU. [LeakyReLU trends](../experiments/results/leaky-trends.csv) · [Paired amplitude test](../experiments/results/leaky-amplitude.csv)

![Figure 1. Decay exponent of the signed shortfall. Markers show per-grid estimates over six widths (top and bottom) and a common exponent across grids over the four widest widths (middle, diamonds). Bars are pointwise 95% seed-bootstrap intervals. The top and middle panels use mirrored initialization. The bottom panel uses independent Gaussian neurons. Vertical lines mark one half and one.](figures/activation-separation.png)

Figure 1. Decay exponent of the signed shortfall. Markers show per-grid estimates over six widths (top and bottom) and a common exponent across grids over the four widest widths (middle, diamonds). Bars are pointwise 95% seed-bootstrap intervals. The top and middle panels use mirrored initialization. The bottom panel uses independent Gaussian neurons. Vertical lines mark one half and one.
<a id="empirical-study--calibrating-the-coefficient-at-three-training-points"></a>

### Calibrating the coefficient at three training points

The mixed and constant targets have the same grid mean and hence the same infinite-width reference at each fixed grid. Their leading finite-width effects nevertheless differ substantially. At $`m=524{,}288`$ the mirrored mixed-target measurements of $`F(m)=\sqrt m\,S_m`$ rise from 1.272 on three nodes to 7.869 on fifteen. The constant-target estimates change from 0.683 to 0.807. On three nodes the respective face integrals predict 1.304715 and 0.693173. To distinguish the mixed-target coefficient from nearby values we concentrated the remaining computation on this single grid. Numerical integration of its two rate-specific face problems gives 0.4132016824 and 1.7179167026. Their fast-minus-slow difference gives 1.3047150202. [Theorem 2](#manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates) identifies the limiting coefficient with this face integral. The quoted digits come from numerical quadrature. [Direct comparisons across grids](../experiments/results/boundary_transport_compare.csv) · [Face integrals](../experiments/results/kink_projection.csv)

The first twelve-family comparison fell below the face-integral value. Combining the two widths $`2^{23}`$ and $`2^{25}`$ as $`2F(2^{25})-F(2^{23})`$ gave 1.302207. This estimator cancels a correction proportional to $`1/\sqrt m`$ in $`F`$. Resolving face crossings and sliding on the same draws moved the estimate farther down, to 1.301975 \[1.300126, 1.303825\]. To separate numerical integration, sampling and width effects, we repeated the *same two-width estimator* on 512 fresh, matched families. Its corrected mean was 1.304154 \[1.303833, 1.304475\]. Of the historical gap to the face integral, $`+0.000232`$ came from the original time step, $`-0.002179`$ from the particular twelve families, and $`-0.000561`$ from the difference between the new ensemble estimate and the limiting prediction. Each of the latter two pointwise intervals excludes zero. [Independent historical-width replication](../experiments/results-next/n3-historical-precision-decomposition.csv)

The leading theorem specifies a limit for $`F(m)`$ and leaves its rate of approach open. We tested the simplest correction on 256 further families, using five widths from $`2^{15}`$ to $`2^{23}`$. If $`F(m)=a+b/\sqrt m`$ over that range, the combination $`F(m)-3F(4m)+2F(16m)`$ vanishes for every starting width. The three measured contrasts jointly depart from zero (Hotelling test $`p=0.0098`$, centered seed bootstrap $`p=0.0074`$). A logarithmic term is plausible because integrating the change in a hidden vector’s length over a range of small initial radii produces a logarithm in the corresponding face calculation. The curvature test detects a departure from the two-parameter fit without choosing a replacement. [Matched curvature test](../experiments/results-next/n3-curvature-joint.csv) · [Radial shell calculation](../experiments/results-next/n3-log-shell.csv)

For the final comparison we registered three widths, $`M,4M,16M`$ with $`M=2^{27}`$, and 64 new seed families shared across all three. The largest network therefore contained 2,147,483,648 neurons. At this width the measured shortfall was $`2.8144\times10^{-5}`$, giving a direct $`F`$ of **1.304225 \[1.304153, 1.304298\]** at step $`1/256`$. Correcting its time step alone gave **1.304161 \[1.304086, 1.304237\]**. Both intervals remain below the limiting reference. This finite-network experiment resolves an offset even at two billion neurons, subject to the stopping and step checks described below. Four direct forecasts made from the preceding independent cohort agreed with the new same-step observation within their combined uncertainty. [Measured coefficients](../experiments/results-next/n3-2b-calibration.csv) · [Prospective forecasts](../experiments/results-next/n3-2b-forecast-validation.csv)

The registered limit estimator, $`F(M)-4F(4M)+4F(16M)`$, cancels both $`1/\sqrt m`$ and $`(\log m)/\sqrt m`$ with free amplitudes. Matched step refinements give **1.304832 \[1.304439, 1.305226\]**, compared with **1.304715** from the face integral. The prespecified relative tolerance was $`\pm0.05\%`$. After including the observed time-step curvature, a conditional estimate of the endpoint tail, and arithmetic sensitivity, the interval is \[1.304348, 1.305319\], inside the tolerance band \[1.304063, 1.305367\]. The upper endpoint clears the tolerance limit by 0.000049. The expanded interval passes the relative-band criterion, though it includes values rounding to both 1.30 and 1.31 at three significant figures. Its coverage pertains to the registered extrapolation and measured numerical allowances. Remaining error from higher-order width dependence has no certified bound in this calculation. [Registered design](../experiments/notes/n3-2b-design.md) · [Interval and allowances](../experiments/results-next/n3-2b-gate.csv)

![Figure 2. Three-node mixed-target calibration. Circles show direct estimates of the scaled shortfall at the three widths after nested step refinement. The diamond shows their registered extrapolation. Thin bars give pointwise 95% sampling intervals across families. The thick bar also includes step, continuation and arithmetic allowances. The dashed line is the numerical face integral, and shading shows its prespecified ±0.05% tolerance band.](figures/calibration.png)

Figure 2. Three-node mixed-target calibration. Circles show direct estimates of the scaled shortfall at the three widths after nested step refinement. The diamond shows their registered extrapolation. Thin bars give pointwise 95% sampling intervals across families. The thick bar also includes step, continuation and arithmetic allowances. The dashed line is the numerical face integral, and shading shows its prespecified ±0.05% tolerance band.
<a id="empirical-study--empirical-generality-beyond-mirrored-initialization"></a>

### Empirical Generality Beyond Mirrored Initialization

With all neurons drawn independently the initial function is random. A network that starts farther from fitting the grid mean can make a larger change during training. Following the original paired experiment ([Conn 2026](#ref-conn2026)), we regress $`D`$ through the origin against $`X=1-Q_Nf_0`$. Its signed shortfall is $`S_m=c_N-\mathbb E[XD]/d`$, with $`d=\mathbb E[X^2]`$. Mirroring sets $`X=1`$ exactly. For ordinary Gaussian Softplus with sharpness 2 we separated the contrast $`D_{\mathrm{stat}}`$ of the two initial empirical tangent-kernel interpolants from the measured training motion $`U=D-D_{\mathrm{stat}}`$. There are 1,024 static families per grid and width. The nonlinear flows use 200, 128 and 96 families per width for grids 3, 5 and 7. This split resolves the small static contribution while preserving the correlation between training motion and initial deficit. [Gaussian static controls](../experiments/results/gaussian-static.csv) · [Signed decomposition](../experiments/results/gaussian-cells.csv)

We retrained each network after reversing *all* its initial readouts, keeping its hidden vectors fixed. Each sign orientation has the ordinary Gaussian law, and the two orientations remain separate networks. Their initial outputs cancel in the average. Their motions can still differ because the two training residuals $`f_0-y`$ differ. The diagnostic $`H_m=\sqrt m\,S_m`$ retains a persistent inverse-square-root term as a nonzero limit. At the largest width the antithetic estimates of $`H_m`$, in units of $`10^{-4}`$, are 0.072 \[−0.948, 1.143\], 0.162 \[−0.491, 0.844\], and −0.367 \[−0.753, 0.003\]. All three signed intervals include zero. The seven-node interval lay narrowly below zero before sign-pair averaging. [Reversed flow endpoints](../experiments/results/activation-flow-softplus2-readout-reversed.csv) · [Sign-paired estimates](../experiments/results/gaussian-paired-cells.csv)

An upper envelope based on the mean absolute sign-paired motion avoids dividing one noisy signed estimate by another. From $`m=512`$ to $`524{,}288`$ this envelope for $`|H_m|`$ shrinks by factors of 19 to 31. For comparison, a pure nonzero law $`S_m=A/m`$ would shrink $`|H_m|`$ to $`1/32`$ of its initial value. The envelope ratio intervals contain $`1/32`$ on the three- and five-node grids. On seven nodes the observed ratio is 5.19% \[3.95%, 6.78%\], above that benchmark. This is evidence of suppression over three decades of width. The widest signed estimate is statistically compatible with zero. Its fitted infinite-width intercept changes sign when the width model includes a logarithmic correction. [Envelope comparisons](../experiments/results-next/gaussian-bridge-softplus.csv) · [Sensitivity to extrapolation](../experiments/results/gaussian-paired-models.csv)

Ordinary Gaussian ReLU retains an appreciable shortfall over the same widths. At $`m=524{,}288`$ the measured $`H_m`$ rises from 1.651 to 8.785 across $`N=3,5,7,9,11`$. The corresponding mirrored estimates run from 1.272 to 5.911. Each of the five paired Gaussian-minus-mirrored differences has a positive pointwise interval. Computing a face prediction from a random initial grid output gives values inside all five ordinary-Gaussian total-shortfall intervals at this width. A more sensitive comparison uses each network’s own initial residual to predict the training motion after removing its empirical static contrast. The observed motion then falls below its matched prediction on all five grids at the original integration step. The discrepancies range from −0.042 to −0.410 on the coefficient scale. On an independent finer-step sample the three-node interval includes zero and the five-node interval remains negative. These finite-network comparisons identify a dependence on initialization and measure the accuracy of the leading face approximation at an observed width. The machine-checked limit in [Theorem 2](#manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates) uses mirrored initialization. [Initialization contrasts](../experiments/results/initialization-comparison.csv) · [Gaussian total contrasts](../experiments/results/gaussian-kink-comparison.csv) · [Matched motion discrepancies](../experiments/results/gaussian-kink-matched-summary.csv)

![Figure 3. Independent Gaussian initialization at width 524,288. A shows the sign-paired scaled Softplus-2 shortfall in units of $`10^{-4}`$. B shows measured scaled ReLU shortfalls and independently integrated face predictions (diamonds). The quadrature intervals are smaller than the markers. C compares measured training motion with the prediction for each network’s own initial residual after subtracting its static contrast (Heun step 1/4). All five observed-minus-predicted intervals in C lie below zero. Measurement bars give pointwise 95% seed-bootstrap intervals.](figures/signed-gaussian.png)

Figure 3. Independent Gaussian initialization at width 524,288. A shows the sign-paired scaled Softplus-2 shortfall in units of $`10^{-4}`$. B shows measured scaled ReLU shortfalls and independently integrated face predictions (diamonds). The quadrature intervals are smaller than the markers. C compares measured training motion with the prediction for each network’s own initial residual after subtracting its static contrast (Heun step 1/4). All five observed-minus-predicted intervals in C lie below zero. Measurement bars give pointwise 95% seed-bootstrap intervals.

## References

<div id="refs" class="references csl-bib-body hanging-indent">

<div id="ref-aitken2020" class="csl-entry">

Aitken, Kyle, and Guy Gur-Ari. 2020. *On the Asymptotics of Wide Networks with Polynomial Activations*. arXiv:2006.06687. <https://arxiv.org/abs/2006.06687>.

</div>

<div id="ref-chizat2019" class="csl-entry">

Chizat, Lénaïc, Edouard Oyallon, and Francis Bach. 2019. “On Lazy Training in Differentiable Programming.” *Advances in Neural Information Processing Systems* 32. <https://proceedings.neurips.cc/paper/2019/hash/ae61485af88f44485775c327ffebfa55-Abstract.html>.

</div>

<div id="ref-cho2009" class="csl-entry">

Cho, Youngmin, and Lawrence K. Saul. 2009. “Kernel Methods for Deep Learning.” *Advances in Neural Information Processing Systems* 22. <https://proceedings.neurips.cc/paper/2009/hash/5751ec3e9a4feab575962e78e006250d-Abstract.html>.

</div>

<div id="ref-clarke1990" class="csl-entry">

Clarke, Frank H. 1990. *Optimization and Nonsmooth Analysis*. Society for Industrial; Applied Mathematics. <https://doi.org/10.1137/1.9781611971309>.

</div>

<div id="ref-conn2026" class="csl-entry">

Conn, Zach. 2026. *Steering a Network’s Inductive Bias with the Hidden-Layer Learning Rate*. Manuscript. <https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/paper/paper-reader.md>.

</div>

<div id="ref-dyer2020" class="csl-entry">

Dyer, Ethan, and Guy Gur-Ari. 2020. “Asymptotics of Wide Networks from Feynman Diagrams.” *International Conference on Learning Representations*. <https://arxiv.org/abs/1909.11304>.

</div>

<div id="ref-filippov1988" class="csl-entry">

Filippov, A. F. 1988. *Differential Equations with Discontinuous Righthand Sides: Control Systems*. Edited by F. M. Arscott. Vol. 18. Mathematics and Its Applications. Springer. <https://doi.org/10.1007/978-94-015-7793-9>.

</div>

<div id="ref-huang2020" class="csl-entry">

Huang, Jiaoyang, and Horng-Tzer Yau. 2020. “Dynamics of Deep Neural Networks and Neural Tangent Hierarchy.” *Proceedings of the 37th International Conference on Machine Learning*, Proceedings of machine learning research, vol. 119: 4542–51. <https://proceedings.mlr.press/v119/huang20l.html>.

</div>

<div id="ref-jacot2018" class="csl-entry">

Jacot, Arthur, Franck Gabriel, and Clément Hongler. 2018. “Neural Tangent Kernel: Convergence and Generalization in Neural Networks.” *Advances in Neural Information Processing Systems* 31. <https://proceedings.neurips.cc/paper/2018/hash/5a4be1fa34e62bb8a6ec6b91d2462f5a-Abstract.html>.

</div>

<div id="ref-demoura2021" class="csl-entry">

Moura, Leonardo de, and Sebastian Ullrich. 2021. “The Lean 4 Theorem Prover and Programming Language.” *Automated Deduction – CADE 28*, 625–35. <https://doi.org/10.1007/978-3-030-79876-5_37>.

</div>

<div id="ref-roberts2022" class="csl-entry">

Roberts, Daniel A., Sho Yaida, and Boris Hanin. 2022. *The Principles of Deep Learning Theory: An Effective Theory Approach to Understanding Neural Networks*. Cambridge University Press. <https://doi.org/10.1017/9781009023405>.

</div>

<div id="ref-mathlib2020" class="csl-entry">

The mathlib Community. 2020. “The Lean Mathematical Library.” *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs*, 367–81. <https://doi.org/10.1145/3372885.3373824>.

</div>

<div id="ref-yang2021" class="csl-entry">

Yang, Greg, and Edward J. Hu. 2021. “Tensor Programs IV: Feature Learning in Infinite-Width Neural Networks.” *Proceedings of the 38th International Conference on Machine Learning*, Proceedings of machine learning research, vol. 139: 11727–37. <https://proceedings.mlr.press/v139/yang21a.html>.

</div>

<div id="ref-zhang2020" class="csl-entry">

Zhang, Yaoyu, Zhi-Qin John Xu, Tao Luo, and Zheng Ma. 2020. “A Type of Generalization Error Induced by Initialization in Deep Neural Networks.” *Proceedings of the First Mathematical and Scientific Machine Learning Conference*, Proceedings of machine learning research, vol. 107: 144–64. <https://proceedings.mlr.press/v107/zhang20a.html>.

</div>

</div>

<a id="numerical-appendix"></a>

## Appendix A. Numerical methods and uncertainty

<a id="numerical-appendix--finite-networks-and-reference-calculations"></a>

### Finite networks and reference calculations

A family consists of runs generated from a common PCG64 seed. The two rates share all initial parameters. In matched-width experiments the smaller networks use prefixes of the larger draw. Mirrored networks contain $`m/2`$ independent triples at total width $`m`$. For live ReLU we evaluate $`Qf=(\pi\sqrt m)^{-1}\sum_j a_j\|w_j\|`$ directly. With globally frozen gates the norm is replaced by $`w_j\cdot w_j(0)/\|w_j(0)\|`$. Within a fixed training sign pattern the parameter triples evolve by a common linear map at each Heun stage. This permits aggregation by sign pattern and direct updates for neurons close to crossing. For smooth activations we use a fourth-order exponential integrator with the full nonlinear network vector field. The training error is the root mean square of $`r=f-y`$ on the grid. The RMS stopping thresholds are $`5\times10^{-13}`$ for mirrored smooth runs and $`10^{-10}`$ for ordinary Gaussian smooth runs, with tighter thresholds on selected draws. Fourfold step refinement on the widest smooth comparisons changed paired $`D`$ by at most $`2.57\times10^{-9}`$ on the original test seed. Independent DOP853 integration checks the untransformed parameter equations at the smallest width. [Piecewise-linear solver](../experiments/relu_flow.cpp) · [Smooth solver](../experiments/activation_flow.py) · [Step tests](../experiments/results/activation-flow-refinement-summary.csv) · [DOP853 check](../experiments/results/activation-flow-dop853.csv)

The population kernel reference uses the constant grid eigenvalue and the circle average of a kernel row, computed separately for each activation and rate. The live ReLU coefficient requires the additional face integral. One program integrates the change in gate moments through time. A second transports scalar initial offsets to their final positions. The two independent evaluations of the single-rate integrals agree to $`5.7\times10^{-11}`$ across the 60 archived cases. In the mixed three-node case both use immediate release when attraction changes to repulsion, the limiting behavior established in [Theorem 2](#manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates). [Population reference program](../experiments/kernel_reference.py) · [Time integral](../experiments/boundary_transport.py) · [Endpoint integral](../experiments/kink_projection.py) · [Face values](../experiments/results/kink_projection.csv)

<a id="numerical-appendix--signed-gaussian-estimation"></a>

### Signed Gaussian estimation

For Softplus with sharpness 2 we use the known $`d=\mathbb E[X^2]`$ and decompose the signed shortfall as
``` math
 S_m=S_{\mathrm{stat}}-\mathbb E[XU]/d,\qquad
 S_{\mathrm{stat}}=c_N-\mathbb E[XD_{\mathrm{stat}}]/d,\qquad U=D-D_{\mathrm{stat}}.
```
Conditioning on the readout magnitudes and hidden vectors integrates the readout signs out of the static estimator. An additional centered quadratic control uses Gaussian radial and angular quadrature. At the widest width the estimates of $`m S_{\mathrm{stat}}`$ for $`N=3,5,7`$ are $`-0.000574,-0.000458,-0.000776`$. Independent calculations of the leading static coefficients give $`-0.000567,-0.000460,-0.000769`$. [Static draws](../experiments/results/gaussian-static.csv) · [Integrated coefficients](../experiments/results/gaussian-static-prefactors.csv)

Write $`v=Q_N f_{0,+}`$ for the original Gaussian sign orientation. Global readout reversal gives $`X_+=1-v`$ and $`X_-=1+v`$. The antithetic dynamic contribution for one family is therefore $`-(U_++U_-)/(2d)+v(U_+-U_-)/(2d)`$. The second term retains the correlation between the initial output and the sign-odd training motion. Each of the 2,544 reversed training pairs shares its seed with an original training pair. Resampling keeps both signs, learning rates and all widths of a family together, with separate strata for the static-only and the flow-plus-static draws. Intervals quoted for this experiment are pointwise 95% seed-bootstrap intervals. For $`H_m=\sqrt m S_m`$ the reported envelope is $`\sqrt m\big(|S_{\mathrm{stat}}|+\mathbb E|X_+U_++X_-U_-|/(2d)\big)`$. This quantity bounds the magnitude of the signed shortfall by averaging absolute paired motion before combining it with the static term. For example, on the four widest seven-node cells an intercept plus $`1/\sqrt m`$ fit to $`H_m`$ gives an intercept of $`-0.585`$ \[$`-1.145,-0.022`$\] in units of $`10^{-4}`$. Adding $`(\log m)/\sqrt m`$ gives $`+0.369`$ \[$`-1.820,2.574`$\] in the same units. [Sign-pair analysis](../experiments/gaussian_transfer.py) · [Intercept estimates](../experiments/results/gaussian-paired-models.csv)

For the Gaussian ReLU comparison, the independent face calculation averages over draws of the initial grid output using sixteen separately scrambled Sobol nets. Its integration uncertainty and the interval across trained networks measure different sources of variation. The matched test evaluates the face formula again, conditional on the reconstructed $`f_0`$ of each actual network. It compares the prediction with $`X\sqrt m(D_{\mathrm{stat}}-D)/d`$ and resamples the per-family differences. Both procedures keep the sign required by the shortfall. [Independent integration](../experiments/results/gaussian-kink-summary.csv) · [Matched calculations](../experiments/gaussian_kink_matched.py) · [Per-family values](../experiments/results/gaussian-kink-matched.csv)

<a id="numerical-appendix--three-node-precision-calculation"></a>

### Three-node precision calculation

The streaming solver reads each of the three widths in chunks. It aggregates neurons certified to retain their training mask and evolves the near-face neurons explicitly. Paired population readouts use extended-precision accumulation. Two static controls and a sampled face control use the same initial draws as the trained network. The face control’s finite-width expectation integrates against the actual Gaussian normal-coordinate density. Subtracting the control and restoring its expectation preserves the finite-width estimand at every width. No coefficient is fitted on the observed training endpoints. [Streaming implementation](../experiments/n3_step_stream.cpp) · [Control construction](../experiments/boundary_transport_precision.py) · [Independent control check](../experiments/boundary_control_check.py)

For any direct value or three-width combination, let $`B_h`$ be its estimate at step $`h=1/256`$. To the 64-family mean of $`B_h`$ we add the mean $`B_{h/2}-B_h`$ on families 196–203, then twice the mean $`B_{h/4}-B_{h/2}`$ on families 196–199. A stratified Welch interval retains dependence within these nested families. The alternative zero-step estimate uses twice the first increment. The sensitivity calculation takes the union of the two sampling intervals and expands each end by $`0.00001878`$ for deviation from linear step convergence, $`0.00006293`$ for endpoint continuation, and $`0.00000751`$ for arithmetic. The continuation allowance applies an exact-flow estimate on a specified Gaussian initialization event to the observed numerical residuals. The arithmetic allowance propagates the largest difference between the two arithmetic implementations on the audited families through the extrapolation weights. [Prespecified interval calculation](../experiments/n3_gate_interval.py) · [Continuation inputs](../experiments/results-next/n3-2b-endpoint-bounds.csv) · [Arithmetic replay](../experiments/results-next/n3-2b-reduction-differences.csv)

Of 456 rate–width–step endpoints, 26 reached the time cap $`1027`$ before registering RMS at or below $`10^{-13}`$. The largest terminal RMS was $`2.00\times10^{-13}`$. Subtracting the projected residual changed the direct $`2^{31}`$ mean at the base step by $`8.1\times10^{-9}`$. The alternate reductions changed the paired coefficient by at most $`7.69\times10^{-8}`$ on the two audited families. Alternative width models on the same three widths give zero-step intercepts of 1.304643 for the two-width inverse-root correction and 1.304706 for the three-width inverse-root-plus-inverse-width correction. The registered model and these alternatives share the same controls and trajectories. Their variation concerns extrapolation beyond the sampled range. [Base endpoints](../experiments/results-next/n3-width-2b.csv) · [First halving](../experiments/results-next/n3-width-2b-h512.csv) · [Second halving](../experiments/results-next/n3-width-2b-h1024.csv) · [Stopping diagnostics](../experiments/results-next/n3-2b-termination.csv) · [Alternative fits](../experiments/results-next/n3-2b-calibration.csv)

From the repository root, enter `experiments/`. With the documented scientific Python environment active and `CIRCLE_PREDECESSOR` set to the pinned checkout, run `python verify_archive.py --solvers` and `python verify_next.py --solvers`. These commands verify the archived data and run independent solver tests. The reproduction guides supply the package versions, seeds and commands for rebuilding the tables. [Width experiments](../experiments/REPRODUCE.md) · [Precision cohorts and replay](../experiments/REPRODUCE-next.md)

<a id="statement-audit"></a>

## Appendix B. Statement audit

The verification used Lean 4.35.0, paper source revision `8774aed` and predecessor revision `5f4f35d`. It rebuilt all local proof sources and their pinned predecessor imports. Both `leanchecker` and `leanchecker-paranoid` accepted the same closed proof export. The 265 modules contain 7,676 safe declarations, including 6,140 theorems. The audit rejected proof placeholders and `native_decide`. The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`. The reproduction guide identifies the exact source and binary hashes. [Rebuild and verify](../formal/README.md) · [Standard replay](../formal/verification-1b/leanchecker.log) · [Paranoid replay](../formal/verification-1b/leanchecker-paranoid.log)

The tables give the hypotheses and quantifiers for each result. Each link in a table points to the exact line or line range of the cited declaration. Names beginning with `Headline`, `Smooth`, `ReLU`, `ActivationBands` or `CounterModel` belong to the namespace `CircleFiniteWidth`. All other names below are fully qualified. The ledger gives the full identifier and axiom dependencies for each declaration. [Declaration ledger](../formal/verification-1b/declarations.tsv) · [Kernel replay receipt](../formal/verification-1b/receipt.json)

<a id="statement-audit--shared-experiment-and-notation"></a>

### Shared experiment and notation

| Paper quantity | Lean declaration and interpretation |
|----|----|
| Grid and averages | [CircleFiniteMesh.angle <span class="source-locator">(FiniteKappaMesh.lean:18)</span>](../formal/FiniteKappaMesh.lean#L18) gives $`u_i=2\pi i/N`$ for $`0\le i<N`$. [MirrorParity.circleGrid <span class="source-locator">(MirrorParity.lean:40–41)</span>](../formal/MirrorParity.lean#L40-L41) gives $`x_i=(\cos u_i,\sin u_i)`$. [HeadlineSmooth.gridMean <span class="source-locator">(HeadlineSmooth.lean:23)</span>](../formal/HeadlineSmooth.lean#L23) is $`Q_N y=N^{-1}\sum_i y_i`$. [CircleStrataPalette.circleReadout <span class="source-locator">(StrataPalette.lean:337–338)</span>](../formal/StrataPalette.lean#L337-L338) uses $`Qf=(2\pi)^{-1}\int_0^{2\pi} f(u)\,du`$. |
| Width, seed and two copies | [SmoothCoercivity.samples <span class="source-locator">(SmoothCoercivity.lean:19–20)</span>](../formal/SmoothCoercivity.lean#L19-L20) takes $`L`$ independent draws from [SmoothCoercivity.gaussianParam <span class="source-locator">(SmoothCoercivity.lean:223–224)</span>](../formal/SmoothCoercivity.lean#L223-L224), the product of three standard normals. [MirrorParity.reflect_apply <span class="source-locator">(MirrorParity.lean:48)</span>](../formal/MirrorParity.lean#L48) pairs $`(a,w)`$ with $`(-a,w)`$. [ReLUExperiment.Physical <span class="source-locator">(ReLUExperiment.lean:26–29)</span>](../formal/ReLUExperiment.lean#L26-L29) uses the same initial state at both rates. [SmoothKernelMotion.kick <span class="source-locator">(SmoothKernelMotion.lean:17)</span>](../formal/SmoothKernelMotion.lean#L17) is $`1/\sqrt{2L}`$ with total width $`m=2L`$. [MirrorParity.mirrored_initial_output <span class="source-locator">(MirrorParity.lean:276–278)</span>](../formal/MirrorParity.lean#L276-L278) gives $`f_0=0`$ for every input. [ReLUMirroredLocalization.mirror_gridR <span class="source-locator">(ReLUMirroredLocalization.lean:52–62)</span>](../formal/ReLUMirroredLocalization.lean#L52-L62) gives the initial training residual $`-y`$. |
| Network, residual and training time | [MirrorParity.residual <span class="source-locator">(MirrorParity.lean:411–413)</span>](../formal/MirrorParity.lean#L411-L413) sums both mirror branches with prefactor $`m^{-1/2}`$ and subtracts the training label, giving $`r_i=f(x_i)-y_i`$. [CircleStrataEndpoint.physical_loss <span class="source-locator">(StrataEndpoint.lean:47–50)</span>](../formal/StrataEndpoint.lean#L47-L50) gives $`\ell=\sum_i r_i^2/(2N)`$. [MirrorParity.field <span class="source-locator">(MirrorParity.lean:74–77)</span>](../formal/MirrorParity.lean#L74-L77) includes the negative sign and $`1/N`$. [SmoothBias.rate <span class="source-locator">(SmoothBias.lean:28)</span>](../formal/SmoothBias.lean#L28) sets the hidden rate to $`1/2`$ or $`2`$. The readout rate is one. |
| Readout and sign | [CircleStrataPalette.queryFeature <span class="source-locator">(StrataPalette.lean:329–332)</span>](../formal/StrataPalette.lean#L329-L332) uses either live ReLU or the initial mask at the query angle in $`Y_{\tau,m}(t)=Qf_{\theta_\tau(t)}`$. [SmoothBias.paired <span class="source-locator">(SmoothBias.lean:32)</span>](../formal/SmoothBias.lean#L32) takes $`N^2(Y_{1/2,m}-Y_{2,m})`$. [HeadlineSmooth.gaussianSlope <span class="source-locator">(HeadlineSmooth.lean:43–44)</span>](../formal/HeadlineSmooth.lean#L43-L44) and [ReLUExperiment.slope <span class="source-locator">(ReLUExperiment.lean:65)</span>](../formal/ReLUExperiment.lean#L65) integrate this contrast to give $`s_m`$. [HeadlineSmooth.shortfall_eq <span class="source-locator">(HeadlineSmooth.lean:62–68)</span>](../formal/HeadlineSmooth.lean#L62-L68) and [ReLUExperiment.shortfall <span class="source-locator">(ReLUExperiment.lean:69–70)</span>](../formal/ReLUExperiment.lean#L69-L70) give $`S_m=c_N-s_m`$. |
| Population operator | [SmoothStaticAtom.assemble <span class="source-locator">(SmoothStaticAtom.lean:38–58)</span>](../formal/SmoothStaticAtom.lean#L38-L58) includes the grid normalization $`1/N`$. [SmoothPopulationSlope.population_circulant <span class="source-locator">(SmoothPopulationSlope.lean:123–146)</span>](../formal/SmoothPopulationSlope.lean#L123-L146) identifies the cyclic symmetry of the expected kernel. [CircleSmoothStatic.residual_deriv <span class="source-locator">(SmoothStaticTaylor.lean:179–181)</span>](../formal/SmoothStaticTaylor.lean#L179-L181) and [CircleSmoothStatic.residual_zero <span class="source-locator">(SmoothStaticTaylor.lean:190–192)</span>](../formal/SmoothStaticTaylor.lean#L190-L192) give $`\dot r^*=-A^* r^*`$ with initial condition $`r^*(0)=-y`$. |
| Population reference | [SmoothPopulationSlope.constantRate <span class="source-locator">(SmoothPopulationSlope.lean:152–153)</span>](../formal/SmoothPopulationSlope.lean#L152-L153) and [SmoothPopulationSlope.constantRow <span class="source-locator">(SmoothPopulationSlope.lean:156–157)</span>](../formal/SmoothPopulationSlope.lean#L156-L157) give $`\lambda_{0,N}(\tau)`$, the constant-mode eigenvalue of the normalized training operator, and $`k_0(\tau)`$, the constant angular row entry before grid normalization. [SmoothPopulationSlope.populationSlope <span class="source-locator">(SmoothPopulationSlope.lean:208–211)</span>](../formal/SmoothPopulationSlope.lean#L208-L211) gives $`b_{\tau,N}=k_0(\tau)/\lambda_{0,N}(\tau)`$ at the endpoint. [SmoothPopulationSlope.finite_slope_formula <span class="source-locator">(SmoothPopulationSlope.lean:285–295)</span>](../formal/SmoothPopulationSlope.lean#L285-L295) adds the factor $`1-e^{-\lambda_{0,N}(\tau)t}`$ at finite time. [HeadlineSmooth.populationReference <span class="source-locator">(HeadlineSmooth.lean:26–27)</span>](../formal/HeadlineSmooth.lean#L26-L27) applies the same signed two-rate contrast to the population slopes. |

<a id="statement-audit--theorem-1.-smooth-activations-and-globally-frozen-relu-gates"></a>

### Theorem 1. Smooth activations and globally frozen ReLU gates

| Hypothesis or conclusion | Lean declaration and quantifiers |
|----|----|
| Activation, grid and labels | [HeadlineSmooth.smooth_law <span class="source-locator">(HeadlineSmooth.lean:183–191)</span>](../formal/HeadlineSmooth.lean#L183-L191) fixes odd $`N\ge3`$ and arbitrary $`y`$ with $`Q_N y=1`$. It assumes $`\sigma\in C^3(\mathbb R)`$, [HeadlineSmooth.boundedDerivatives <span class="source-locator">(HeadlineSmooth.lean:116–118)</span>](../formal/HeadlineSmooth.lean#L116-L118) and [HeadlineSmooth.positiveGram <span class="source-locator">(HeadlineSmooth.lean:80–81)</span>](../formal/HeadlineSmooth.lean#L80-L81). One constant bounds $`\lvert\sigma(0)\rvert`$ and the suprema of $`\lvert\sigma^{(j)}\rvert`$ for $`j=1,2,3`$. The Gram condition is strict positivity of the Rayleigh form of [SmoothStaticAtom.populationAtom <span class="source-locator">(SmoothStaticAtom.lean:223–224)</span>](../formal/SmoothStaticAtom.lean#L223-L224) at both rates. |
| Physical models | [SmoothStaticAtom.Model.site <span class="source-locator">(SmoothStaticAtom.lean:27–29)</span>](../formal/SmoothStaticAtom.lean#L27-L29) and [MirrorParity.globalFrozen <span class="source-locator">(MirrorParity.lean:408–409)</span>](../formal/MirrorParity.lean#L408-L409) define the frozen feature at input $`x`$ as $`\mathbf 1_{w(0)\cdot x>0}\,w(t)\cdot x`$. Both layers train. [HeadlineSmooth.physical <span class="source-locator">(HeadlineSmooth.lean:36–40)</span>](../formal/HeadlineSmooth.lean#L36-L40) certifies the smooth or frozen parameter paths that enter the Gaussian mean. |
| Finite observation times | [HeadlineSmooth.finiteTimeLaw <span class="source-locator">(HeadlineSmooth.lean:122–124)</span>](../formal/HeadlineSmooth.lean#L122-L124) gives $`c>0`$, $`C\ge0`$ such that for every $`L>0`$ and every deterministic $`0\le t\le e^{cm}`$, one has $`\lvert c_N(t)-s_m(t)\rvert\le C/m`$. The constants may depend on the fixed problem. Increasing $`C`$ gives one positive upper bound for the finite-time and endpoint estimates. |
| Conditional endpoint | [HeadlineSmooth.conditionalEndpointLaw <span class="source-locator">(HeadlineSmooth.lean:140–146)</span>](../formal/HeadlineSmooth.lean#L140-L146) gives $`b>0`$, $`C\ge0`$ and, for every sufficiently large $`L`$, one measurable $`G`$ common to both rates with $`\Pr(G^c)\le4N^2e^{-bm}`$ and $`\Pr(G)\ge1/2`$. For [HeadlineSmooth.conditionalSlope <span class="source-locator">(HeadlineSmooth.lean:47–50)</span>](../formal/HeadlineSmooth.lean#L47-L50), the paired integral on $`G`$ divided by $`\Pr(G)`$, the bound is $`\lvert c_N(\infty)-s_{m\mid G}(\infty)\rvert\le C/m`$. [HeadlineSmooth.interpolates <span class="source-locator">(HeadlineSmooth.lean:128–135)</span>](../formal/HeadlineSmooth.lean#L128-L135) specifies parameter and angular-readout convergence and zero limiting training residual for every seed in $`G`$ at both rates. |
| Unconditional frozen endpoint | [HeadlineSmooth.frozen_law <span class="source-locator">(HeadlineSmooth.lean:195–205)</span>](../formal/HeadlineSmooth.lean#L195-L205) proves the preceding two conclusions and [HeadlineSmooth.unconditionalEndpointLaw <span class="source-locator">(HeadlineSmooth.lean:150–152)</span>](../formal/HeadlineSmooth.lean#L150-L152) for every fixed odd $`N\ge3`$ and mean-one target. The latter bound is $`C/m`$ on the whole Gaussian law for every positive $`L`$. [HeadlineSmooth.frozen_every_seed <span class="source-locator">(HeadlineSmooth.lean:209–212)</span>](../formal/HeadlineSmooth.lean#L209-L212) identifies the endpoint as the actual readout limit for every seed. |
| Polynomial bound used at exceptional seeds | [CircleStrataEndpoint.live_clarke_endpoint <span class="source-locator">(StrataEndpoint.lean:485–496)</span>](../formal/StrataEndpoint.lean#L485-L496) and [CircleStrataEndpoint.frozen_clarke_endpoint <span class="source-locator">(StrataEndpoint.lean:500–511)</span>](../formal/StrataEndpoint.lean#L500-L511) hold for each $`N>0`$, target and $`\tau>0`$, with a width-independent $`C>0`$ for all positive widths, initial states and admissible paths of the given model. With $`B=1+m+\lVert\theta(0)\rVert_\infty`$ from [CircleStrataEndpoint.radius <span class="source-locator">(StrataEndpoint.lean:20)</span>](../formal/StrataEndpoint.lean#L20), [CircleStrataEndpoint.PhysicalEndpoint <span class="source-locator">(StrataEndpoint.lean:388–395)</span>](../formal/StrataEndpoint.lean#L388-L395) bounds total length in the $`(a,w/\sqrt\tau)`$ metric and limiting parameter sup norm by $`CB^{18}`$, and absolute limiting circle readout by $`CB^{37}`$. [ReLUExperiment.endpoint_rms <span class="source-locator">(ReLUExperiment.lean:89–115)</span>](../formal/ReLUExperiment.lean#L89-L115) controls the live contrast in Gaussian mean square. |
| Smooth endpoint counterexample | [HeadlineSmooth.sharpness <span class="source-locator">(HeadlineSmooth.lean:217–244)</span>](../formal/HeadlineSmooth.lean#L217-L244) uses [ActivationBands.sigma <span class="source-locator">(ActivationBands.lean:28)</span>](../formal/ActivationBands.lean#L28), $`N=3`$, and [CounterModel.target <span class="source-locator">(CounterModel.lean:16)</span>](../formal/CounterModel.lean#L16). The activation and every derivative are bounded, the Gram is strictly positive, and both the finite and conditional endpoint laws hold. For $`m=6b`$, $`b\ge8`$, both rates interpolate and converge on [SmoothCounterexampleLink.rare <span class="source-locator">(SmoothCounterexampleLink.lean:165–166)</span>](../formal/SmoothCounterexampleLink.lean#L165-L166). On this measurable set the positive part of the slow-minus-fast contrast has infinite integral. The full signed contrast is nonintegrable. |

<a id="statement-audit--theorem-2.-signed-endpoint-law-for-moving-relu-gates"></a>

### Theorem 2. Signed endpoint law for moving ReLU gates

| Hypothesis or conclusion | Lean declaration and quantifiers |
|----|----|
| Physical selections | [ReLUClarkeExperiment.Selection <span class="source-locator">(ReLUClarkeExperiment.lean:20–26)</span>](../formal/ReLUClarkeExperiment.lean#L20-L26) specifies mirrored start, seed measurability at each nonnegative time, coordinatewise absolute continuity on compact time intervals, and the rate-weighted Clarke inclusion almost everywhere along every seed path. [ReLUClarkeExperiment.exists_selection <span class="source-locator">(ReLUClarkeExperiment.lean:34–53)</span>](../formal/ReLUClarkeExperiment.lean#L34-L53) proves existence for all widths and labels. The selection may depend on the entire sample and on the rate. |
| Endpoints over the full Gaussian law | [ReLUClarkeExperiment.every_seed_endpoint <span class="source-locator">(ReLUClarkeExperiment.lean:55–59)</span>](../formal/ReLUClarkeExperiment.lean#L55-L59) identifies the angular output limit of each copy, and [ReLUClarkeExperiment.integrable_contrast <span class="source-locator">(ReLUClarkeExperiment.lean:61–65)</span>](../formal/ReLUClarkeExperiment.lean#L61-L65) gives an integrable signed contrast for every positive pair count. [HeadlineReLU.populationReference_eq <span class="source-locator">(HeadlineReLU.lean:61–68)</span>](../formal/HeadlineReLU.lean#L61-L68) gives the common reference $`c_N=N^2(b_{1/2,N}-b_{2,N})`$ with $`k_0(\tau)=(2+\tau)/\pi^2`$. The sampled rates in [CircleFiniteMesh.rate0 <span class="source-locator">(FiniteKappaMesh.lean:21)</span>](../formal/FiniteKappaMesh.lean#L21) use a grid average. |
| Two signed limits | [HeadlineReLU.mixed_endpoint <span class="source-locator">(HeadlineReLUComplete.lean:23–30)</span>](../formal/HeadlineReLUComplete.lean#L23-L30) takes $`y_i=1+\cos u_i`$ and [HeadlineReLU.constant_endpoint <span class="source-locator">(HeadlineReLUComplete.lean:33–40)</span>](../formal/HeadlineReLUComplete.lean#L33-L40) takes $`y_i=1`$. For each fixed odd $`N\ge3`$ and every sequence of measurable selections, $`\sqrt{2L}\,S_{2L}(N)\to\kappa(N)`$ as $`L\to\infty`$. Here both $`S_{2L}`$ and its reference are evaluated at $`t=\infty`$. For each finite network the readout limit as training time tends to infinity is taken first. |
| Positivity and separation | [HeadlineReLU.coefficient_limits <span class="source-locator">(HeadlineReLU.lean:175–184)</span>](../formal/HeadlineReLU.lean#L175-L184) gives strict positivity of both endpoint coefficients at every odd $`N\ge3`$. [HeadlineReLU.separation <span class="source-locator">(HeadlineReLUComplete.lean:44–53)</span>](../formal/HeadlineReLUComplete.lean#L44-L53) gives $`m S_m(N)\to+\infty`$ for each target and every such selection. [HeadlineReLU.coupled_law <span class="source-locator">(HeadlineReLUComplete.lean:19–20)</span>](../formal/HeadlineReLUComplete.lean#L19-L20) packages the two physical limits, their signs, the grid-size limits and the sliding witness. |
| Scalar normal paths | [ReLUTargetModes.raw <span class="source-locator">(ReLUTargetModes.lean:28–29)</span>](../formal/ReLUTargetModes.lean#L28-L29) has the sign $`r^*=f^*-y`$. [ReLUFacePrimitive.ambient <span class="source-locator">(ReLUFacePrimitive.lean:24–25)</span>](../formal/ReLUFacePrimitive.lean#L24-L25) and [ReLUFaceOrientation.tangentGate <span class="source-locator">(ReLUFaceOrientation.lean:20–21)</span>](../formal/ReLUFaceOrientation.lean#L20-L21) give the off-node $`u`$ and $`g_l^0`$. With $`s=-r_i^*/N`$, [ReLUTargetModes.physical_sides <span class="source-locator">(ReLUTargetModes.lean:100–118)</span>](../formal/ReLUTargetModes.lean#L100-L118) identifies the inactive and active velocities $`u`$ and $`u+s`$. [CircleKappaLargeGrid.PathFamily <span class="source-locator">(KappaPathTrace.lean:24–37)</span>](../formal/KappaPathTrace.lean#L24-L37) supplies the shared initial label $`z`$ and the two signed paths with velocities $`\pm(u+s g_\pm)`$. |
| Projected integrand | [ReLUFaceContraction.paired_face <span class="source-locator">(ReLUFaceContraction.lean:91–101)</span>](../formal/ReLUFaceContraction.lean#L91-L101) gives the physical kernel contraction with the off-node gates fixed. [CircleKink.projectedFace <span class="source-locator">(ClarkeKink.lean:201)</span>](../formal/ClarkeKink.lean#L201) is $`(s/2-u)D_1-sD_2`$. In [CircleKappaGate.projected <span class="source-locator">(KappaGateEnvelope.lean:18–19)</span>](../formal/KappaGateEnvelope.lean#L18-L19) the centered velocity is $`U=u+s/2`$ by [ReLUFaceOrientation.mixed_velocity <span class="source-locator">(ReLUFaceOrientation.lean:212–231)</span>](../formal/ReLUFaceOrientation.lean#L212-L231), so $`-UD_1+s(D_1-D_2)`$ is precisely the displayed integrand. |
| Mixed-target coefficient | [ReLUHeadlinePrefix.Mesh <span class="source-locator">(ReLUHeadlinePrefix.lean:28–29)</span>](../formal/ReLUHeadlinePrefix.lean#L28-L29) indexes the two tangent orientations at each training node. [ReLUHeadlinePrefix.scale <span class="source-locator">(ReLUHeadlinePrefix.lean:26)</span>](../formal/ReLUHeadlinePrefix.lean#L26) and [ReLUHeadlinePrefix.flux <span class="source-locator">(ReLUHeadlinePrefix.lean:31–33)</span>](../formal/ReLUHeadlinePrefix.lean#L31-L33) give the factor $`N b_{\tau,N}\tau^2/(2\pi)`$ and time integrand for [ReLUHeadlinePrefix.singleEndpoint <span class="source-locator">(ReLUHeadlinePrefix.lean:38–39)</span>](../formal/ReLUHeadlinePrefix.lean#L38-L39). [ReLUHeadlinePrefix.pairedPrefix <span class="source-locator">(ReLUHeadlinePrefix.lean:87–89)</span>](../formal/ReLUHeadlinePrefix.lean#L87-L89) uses the shortfall sign, $`C_{2,N}-C_{1/2,N}`$. [ReLUMixedCanonical.kappaMixed <span class="source-locator">(ReLUMixedCanonical.lean:111–112)</span>](../formal/ReLUMixedCanonical.lean#L111-L112) multiplies [CircleFiniteMesh.normalizedKappa <span class="source-locator">(MixedTransport.lean:32–33)</span>](../formal/MixedTransport.lean#L32-L33) by $`N`$ on odd grids $`N\ge3`$. [ReLUMixedCanonical.realizes <span class="source-locator">(ReLUMixedCanonical.lean:114–117)</span>](../formal/ReLUMixedCanonical.lean#L114-L117) identifies its value on each pair of selected scalar path families. |
| Slow three-node resonance | [HeadlineReLU.common_split_event <span class="source-locator">(HeadlineReLUComplete.lean:58–64)</span>](../formal/HeadlineReLUComplete.lean#L58-L64) excludes coincident roots near the population crossing on one event of probability tending to one. [ReLUSymmetricRelease.slow_center_release_tracking <span class="source-locator">(ReLUSymmetricRelease.lean:239–272)</span>](../formal/ReLUSymmetricRelease.lean#L239-L272) identifies the immediately released limiting modulus for almost every label. [ReLUImmediate.flux_unique <span class="source-locator">(ReLUImmediate.lean:149–180)</span>](../formal/ReLUImmediate.lean#L149-L180) gives the same projected response whichever outgoing side is selected. |

<a id="statement-audit--theorem-3.-target-dependence-and-pure-sliding"></a>

### Theorem 3. Target dependence and pure sliding

| Quantity or conclusion | Lean declaration and scope |
|----|----|
| Constant-target coefficient | [CircleConstKappa.single <span class="source-locator">(KappaConstLimit.lean:29–30)</span>](../formal/KappaConstLimit.lean#L29-L30) and [CircleKink.constantCoeff <span class="source-locator">(ClarkeKink.lean:205)</span>](../formal/ClarkeKink.lean#L205) give $`C_{\tau,N}=\tau^2 b_{\tau,N}/(8\pi\lambda_{0,N}(\tau)^2)`$. [CircleConstKappa.paired <span class="source-locator">(KappaConstLimit.lean:32)</span>](../formal/KappaConstLimit.lean#L32) gives $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)=C_{2,N}-C_{1/2,N}`$. [CircleConstKappa.physical_paired <span class="source-locator">(KappaConstLimit.lean:284–290)</span>](../formal/KappaConstLimit.lean#L284-L290) identifies this formula with the actual face integrals. |
| Gate moments | [CircleKappaGate.initGate <span class="source-locator">(KappaGateEnvelope.lean:11)</span>](../formal/KappaGateEnvelope.lean#L11) gives $`h(z)=\mathbf1_{z>0}`$. [CircleKappaGate.D <span class="source-locator">(KappaGateEnvelope.lean:16)</span>](../formal/KappaGateEnvelope.lean#L16) integrates [CircleKappaGate.traceDensity <span class="source-locator">(KappaGateEnvelope.lean:13–14)</span>](../formal/KappaGateEnvelope.lean#L13-L14), namely $`g_+^p+g_-^p-2h`$, against Lebesgue measure in the initial scalar label $`z`$. |
| Clock and quantifier in time | For the constant target put $`a=\lambda_{0,N}(\tau)`$ and $`Q_N^{\mathrm{clock}}(t)=(1-e^{-at})/(Na)`$, given by [CircleKink.constantClock <span class="source-locator">(ClarkeKink.lean:550)</span>](../formal/ClarkeKink.lean#L550). For the explicit sliding representative, [CircleConstKappa.constant_defects <span class="source-locator">(KappaConstLimit.lean:94–101)</span>](../formal/KappaConstLimit.lean#L94-L101) gives $`D_1=0`$ and $`D_2=-Q_N^{\mathrm{clock}}(t)/4<0`$ at every $`t>0`$. [CircleKink.moment <span class="source-locator">(ClarkeKink.lean:168–169)</span>](../formal/ClarkeKink.lean#L168-L169) uses exponent $`p+1`$ internally. For every admissible oriented family, [HeadlineReLU.pure_sliding <span class="source-locator">(HeadlineReLU.lean:165–173)</span>](../formal/HeadlineReLU.lean#L165-L173) gives the same values for Lebesgue-almost-every $`t>0`$ at each node, orientation and benchmark rate. |
| Large-grid limit for the mixed target | [HeadlineReLU.odd_ratio_tendsto <span class="source-locator">(HeadlineReLU.lean:71–76)</span>](../formal/HeadlineReLU.lean#L71-L76) takes $`N\to\infty`$ through odd integers after the width limit at fixed grid. [CircleKappa.continuumPaired <span class="source-locator">(KappaPositive.lean:45)</span>](../formal/KappaPositive.lean#L45) subtracts the two single-rate limits, each evaluated by [CircleKappa.continuumCoeff_eq <span class="source-locator">(KappaPositive.lean:83–90)</span>](../formal/KappaPositive.lean#L83-L90). [CircleKappa.continuumPaired_enclosure <span class="source-locator">(KappaPositive.lean:102–117)</span>](../formal/KappaPositive.lean#L102-L117) proves $`0.53930430860<\lim\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)/N<0.53930430862`$. |
| Large-grid limit for the constant target | [CircleConstKappa.paired_limit <span class="source-locator">(KappaConstLimit.lean:316–322)</span>](../formal/KappaConstLimit.lean#L316-L322) gives $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)\to21\pi^3/800`$ and [CircleConstKappa.normalized_limit <span class="source-locator">(KappaConstLimit.lean:324–325)</span>](../formal/KappaConstLimit.lean#L324-L325) gives $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)/N\to0`$. [CircleConstKappa.enclosure <span class="source-locator">(KappaConstLimit.lean:327–330)</span>](../formal/KappaConstLimit.lean#L327-L330) places the limiting constant strictly between $`0.81391476285786`$ and $`0.81391476285788`$. The constant-coefficient formulas have these limits through all natural numbers. The physical endpoint theorems concern odd grids. |

<a id="statement-audit--formalization-certificate-and-ai-declaration"></a>

### Formalization certificate and AI declaration

To allow independent inspection of the headline theorem statements without reading any project-local definitions or predecessor modules, the repository provides a standalone Mathlib-only specification ([Challenge/Basic.lean](../Challenge/Basic.lean)) paired with a zero-sorry proof ([Solution/Basic.lean](../Solution/Basic.lean)) and a comparator manifest ([comparator.json](../Comparator/comparator.json)). Running the verification script ([verify_challenge.py](../scripts/verify_challenge.py)) typechecks the challenge with only Mathlib on `LEAN_PATH`, compiles the solution with warnings treated as errors, checks exact Lean kernel `Expr` equality for all three theorem types, and runs the 46-theorem axiom audit ([VerifyAxioms.lean](../VerifyAxioms.lean)). All 265 modules in `formal/` and the pinned predecessor remain unaltered and cryptographically verified by both `leanchecker` and `leanchecker-paranoid`.

| Certificate item | Specification, proof, and verification artifact |
|----|----|
| Theorem 1 (Mathlib-only comparator) | [Challenge.smooth_and_frozen_inverse_width_law <span class="source-locator">(Challenge/Basic.lean:63–211)</span>](../Challenge/Basic.lean#L63-L211) states the smooth $`C^3`$ finite-time and conditional endpoint laws, the globally frozen ReLU unconditional endpoint law, and the bounded-$`C^\infty`$ nonintegrable counterexample directly over Mathlib primitives. [Challenge.smooth_and_frozen_inverse_width_law <span class="source-locator">(Solution/Basic.lean:160–482)</span>](../Solution/Basic.lean#L160-L482) proves the exact statement with zero `sorry` and strictly `[propext, Classical.choice, Quot.sound]`. |
| Theorem 2 (Mathlib-only comparator) | [Challenge.moving_relu_sqrt_width_separation <span class="source-locator">(Challenge/Basic.lean:233–311)</span>](../Challenge/Basic.lean#L233-L311) states existence, all-seed endpoint convergence, integrability, strict positivity, $`\Theta(m^{-1/2})`$ endpoint limits, and $`O(1/m)`$ divergence across all measurable global Clarke selections. [Challenge.moving_relu_sqrt_width_separation <span class="source-locator">(Solution/Basic.lean:485–613)</span>](../Solution/Basic.lean#L485-L613) proves the exact statement with zero `sorry`. |
| Theorem 3 (Mathlib-only comparator) | [Challenge.large_grid_limits_and_pure_sliding <span class="source-locator">(Challenge/Basic.lean:328–420)</span>](../Challenge/Basic.lean#L328-L420) states the distinct large-grid limits for the mixed and constant targets, their certified enclosures, and a.e. vanishing $`D_1`$ with strictly negative $`D_2`$ for pure sliding. [Challenge.large_grid_limits_and_pure_sliding <span class="source-locator">(Solution/Basic.lean:616–832)</span>](../Solution/Basic.lean#L616-L832) proves the exact statement with zero `sorry`. |
| Metadata and AI disclosure | Formalization metadata follows the Palomar schema in [formalization.yaml](../formalization.yaml), and full disclosure of AI-assisted formalization and exposition is recorded in [AI_DISCLOSURE.md](../AI_DISCLOSURE.md). Automated AI systems assisted with Lean proof engineering, refactoring, and manuscript editing under the author’s direction; every formal mathematical claim is independently verified by Lean 4.35.0, `leanchecker`, and `leanchecker-paranoid` against standard foundational axioms only. |
