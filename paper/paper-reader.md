<a id="manuscript"></a>

# Moving ReLU Gates Break the $`O(1/m)`$ Finite-Width Bias Law: <span class="subtitle">A Machine-Checked Separation</span>

**Author** Zach Conn

**Abstract.** Two networks start from the same weights, train on the same data, and differ only in the learning rate of the hidden layer. How accurately does the infinite-width tangent kernel predict the difference between their means on the circle? On every fixed odd grid of at least three points, mirrored Gaussian initialization gives an $`O(1/m)`$ signed bias over exponentially long training windows for $`C^3`$ activations with bounded first three derivatives and positive definite population Grams. Globally freezing the ReLU gates gives the same bound at infinite time. Allowing those gates to move gives a strictly positive $`m^{-1/2}`$ correction at the endpoint, for both a constant target and a constant plus its first cosine harmonic. The result holds for every measurable selection of global Clarke flows. The constant target isolates sliding along an activation boundary. Adding the cosine changes how the coefficient scales with grid size. We prove all three results in Lean 4. On the three-point grid, a prespecified extrapolation from finite networks with up to 2,147,483,648 neurons gives 1.304832 for the mixed-target coefficient, compared with a face-integral calculation of 1.304715.

**Contents** [The inverse-width law](#smooth-proof) · [The moving-gate coefficient](#relu-proof) · [Empirical study](#empirical-study) · [References](#references) · [Appendix A. Numerical methods and uncertainty](#numerical-appendix) · [Appendix B. Statement audit](#statement-audit) · [PDF](paper.pdf) · [Offline HTML](paper.html)

<a id="manuscript--introduction"></a>

## Introduction

Fitting a grid of points on the circle leaves room for different predictions on the arcs between them. One way to measure the difference is to train two copies of the same network, move the hidden weights twice as fast in one copy and half as fast in the other, then integrate each fitted function over the entire circle. Earlier work computed this difference for the population tangent kernel and compared its predictions with finite networks at a common training horizon ([Conn 2026](#ref-conn2026)). Here we ask how much the kernel overpredicts or underpredicts the two-rate difference after averaging over networks of width $`m`$.

There are two sources of error. Sampling finitely many initial neurons gives a random tangent kernel. Training then changes that kernel through the motion of those same neurons. A mirrored initialization cancels the initial output and lets us study both effects in a network whose weights still move. We compare a trainable model with fixed activation regions to one with moving regions. The two ReLU models agree at initialization, including their tangent kernels almost surely. Their expected endpoint predictions approach the common infinite-width reference at different rates.

The sign matters in this experiment. Errors in opposite directions can cancel in the mean, while two copies with a shared seed can fluctuate together. A bound on the distance between a network trajectory and its kernel trajectory leaves both effects unresolved. The observable below fixes the order of subtraction and takes the expectation over the paired copies. This permits a direct test of whether the leading change due to gate motion survives averaging over the initial weights.

<a id="manuscript--the-paired-learning-rate-experiment"></a>

## The paired learning-rate experiment

Write $`x(u)=(\cos u,\sin u)`$ and take $`x_j=x(u_j)`$ at $`u_j=2\pi j/N`$, $`0\le j<N`$. The circular and grid averages are

``` math
Qh=\frac{1}{2\pi}\int_0^{2\pi} h(x(u))\,du,
\qquad Q_N h=\frac{1}{N}\sum_{j=0}^{N-1}h(x_j).
```

We use the same $`Q_N`$ for the mean of a vector of grid labels $`y=(y_j)`$. Throughout the three theorems, $`N\ge3`$ is odd and $`Q_Ny=1`$. The network has no biases. Its output, training residual, and loss are

``` math
 f_\theta(x)=\frac{1}{\sqrt m}\sum_{k=1}^m a_k\sigma(w_k\cdot x),
 \qquad r_j=f_\theta(x_j)-y_j,\qquad
 \mathcal L(\theta)=\frac{1}{2N}\sum_{j=0}^{N-1}r_j^2 .
```

Draw $`L`$ independent triples $`(a_k,w_k)`$ from the standard Gaussian law on $`\mathbb R\times\mathbb R^2`$. Append $`L`$ partners $`(-a_k,w_k)`$ to obtain total width $`m=2L`$. This is the two-layer form of antisymmetrical initialization ([Zhang et al. 2020](#ref-zhang2020)). The initial output is zero for every input, so $`r(0)=-y`$. Each training copy uses all $`2L`$ neurons and the same draw. Both train the readouts at rate one. The hidden rate is $`\tau=1/2`$ in the slow copy and $`\tau=2`$ in the fast copy. Away from activation boundaries the equations are $`\dot a_k=-\partial_{a_k}\mathcal L`$ and $`\dot w_k=-\tau\nabla_{w_k}\mathcal L`$.

For live ReLU, $`\sigma(s)=[s]_+`$. At a kink we use an absolutely continuous solution whose velocity lies almost everywhere in the closed convex hull of essential limiting values of the weighted negative gradient ([Clarke 1990, chap. 2](#ref-clarke1990)). A *measurable selection* assigns each seed a global solution with measurable state at each time. The two rates can use different selections, and the selection can depend on the full seed. In the globally frozen model the feature at every training and query point is $`\mathbf1_{\{w_k(0)\cdot x>0\}}\,w_k(t)\cdot x`$. Both $`a_k`$ and $`w_k`$ continue to train. In particular the frozen model retains changes in the magnitudes and relative positions of weights within its prescribed masks.

The observed scalar at rate $`\tau`$ is $`Y_{\tau,m}(t)=Qf_{\theta_\tau(t)}`$. Define the population-level paired slope and its signed shortfall by

``` math
 s_m(t)=N^2\mathbb E\big[Y_{1/2,m}(t)-Y_{2,m}(t)\big],
 \qquad S_m(t)=c_N(t)-s_m(t).
```

Under squared loss, the infinite-width tangent kernel generates a linear flow on the grid predictions ([Jacot et al. 2018](#ref-jacot2018)). Here $`c_N(t)`$ is the same slow-minus-fast contrast, with the same factor $`N^2`$, for the flow generated by the initialization-averaged tangent kernel of the specified model. The factor $`N^2`$ is inherited from the circle experiment and is part of the units in every reported coefficient. Mirroring makes the initial grid deficit $`Q_N(y-f_0)`$ exactly one, so the slope equals the scaled contrast itself. A positive $`S_m`$ means the finite network delivers less of the two-rate difference than the kernel predicts.

The reference can be calculated from one grid eigenvalue and one circle integral at each rate. Write $`k_\tau`$ for the population tangent kernel, $`A^*_{ij}=k_\tau(x_i,x_j)/N`$ for its training operator, $`\lambda_{0,N}(\tau)`$ for the eigenvalue on the constant grid vector, and $`k_0(\tau)=Q[k_\tau(\cdot,x_0)]`$. Rotation invariance makes the last quantity the same at every node. Starting from $`r^*(0)=-y`$, the kernel residual is $`r^*(t)=-e^{-tA^*}y`$. The kernel circle mean at each rate is

``` math
 b_{\tau,N}\big(1-e^{-\lambda_{0,N}(\tau)t}\big),
 \qquad b_{\tau,N}=\frac{k_0(\tau)}{\lambda_{0,N}(\tau)} .
```

Thus $`c_N(\infty)=N^2(b_{1/2,N}-b_{2,N})`$ whenever the population Gram is positive definite. For either ReLU model $`k_0(\tau)=(2+\tau)/\pi^2`$. The two targets used below have the same grid mean and hence the same reference. The dependence of their shortfalls on the target comes from finite-network training.

<a id="manuscript--main-results"></a>

## Main results

<a id="manuscript--theorem-1.-smooth-activations-and-globally-frozen-relu-gates"></a>

### Theorem 1. Smooth activations and globally frozen ReLU gates

Let $`\sigma\in C^3(\mathbb R)`$ have bounded first, second and third derivatives. Assume the initialization-averaged grid Gram is positive definite at both rates. There are $`c,C>0`$, independent of width and time, such that for every positive even $`m`$,

``` math
 \sup_{0\le t\le e^{cm}} |S_m(t)|\le C/m.
```

For all sufficiently large even $`m`$ there is one measurable seed event $`G_m`$ for both rates, with $`\Pr(G_m)\ge1/2`$ and $`\Pr(G_m^c)\le 4N^2e^{-b m}`$ for some $`b>0`$. On $`G_m`$ both parameter paths converge, their limits interpolate every training label, and the circle readouts converge. With $`s_{m\mid G_m}(\infty)`$ defined by conditioning the paired expectation on this event, $`|c_N(\infty)-s_{m\mid G_m}(\infty)|\le C/m`$.

Globally frozen ReLU satisfies both conclusions. It also satisfies the unconditional endpoint estimate $`|S_m(\infty)|\le C/m`$ at every positive even width. For both frozen and live ReLU, every initial state and every global Clarke flow have finite parameter length and a circle-readout limit. More precisely, at fixed $`N,y,\tau`$ let $`B=1+m+\|\theta(0)\|_\infty`$ and measure length in the norm $`\|v\|_\tau^2=\sum_k(v_{a_k}^2+\|v_{w_k}\|_2^2/\tau)`$. The length is at most $`C B^{18}`$, and the absolute terminal circle mean at most $`C B^{37}`$. These all-seed bounds give an integrable majorant even for initial states with very small empirical Gram eigenvalues.

The conditioning in the smooth theorem is necessary under its stated hypotheses. There exists a bounded $`C^\infty`$ activation with all derivatives bounded and both population Grams positive definite on the three-point grid. For $`y_j=1+\cos u_j`$ and each $`m=6b`$ with integer $`b\ge8`$, a measurable set of seeds gives convergence and interpolation at both rates. On this set the positive part of $`N^2(Y_{1/2,m}(\infty)-Y_{2,m}(\infty))`$ has infinite Gaussian integral. This example satisfies the finite-time and conditional endpoint conclusions above. [Smooth and frozen laws](../formal/HeadlineSmooth.lean) · [All-seed length estimates](../formal/StrataEndpoint.lean)

<a id="manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates"></a>

### Theorem 2. Signed endpoint law for moving ReLU gates

Take either $`y_j=1+\cos u_j`$ (mixed) or $`y_j=1`$ (constant). For every fixed odd $`N\ge3`$ there are deterministic coefficients $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)>0`$ and $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)>0`$. For the corresponding target $`h`$ and every sequence of measurable selections of global Clarke flows,

``` math
 \lim_{L\to\infty}\sqrt{2L}\,S_{2L}(\infty)=\kappa_{\mathrm{mir}}^{h}(N).
```

Measurable selections exist, and the contrast under the expectation is integrable. Each endpoint is the actual limit of the finite network as training time tends to infinity. Width tends to infinity after this endpoint is taken. In particular $`mS_m(\infty)\to+\infty`$ for either target, so an inverse-width bound cannot hold for live ReLU on any of these grids. The limits concern the signed mean over seeds. Individual samples also have a random initial Gram, and the size of an individual shortfall need not determine the bias. [Coupled endpoint laws](../formal/HeadlineReLUComplete.lean) · [Measurable global selections](../formal/ReLUClarkeExperiment.lean)

To define the coefficient, consider the training face $`w\cdot x_i=0`$. In the hidden plane it has two tangential directions. At either direction let $`g_l^0`$ denote the binary gate at node $`l\ne i`$, set $`s=-r_i^*/N`$, and put $`u=-N^{-1}\sum_{l\ne i}g_l^0(x_l\cdot x_i)r_l^*`$. The two mirror branches start at a common rescaled normal coordinate $`z`$ and have velocities $`\dot z_\pm=\pm(u+s g_\pm)`$, with $`g_\pm\in\partial[z_\pm]_+`$. At the resonant three-point mixed face of the slow copy the physical continuation releases captured mass immediately when the face changes from attracting to repelling. Either outgoing side gives the same projected integral. Write $`g_0=\mathbf1_{\{z>0\}}`$ and

``` math
 D_p(t)=\int_{\mathbb R}\big(g_+(t,z)^p+g_-(t,z)^p-2g_0\big)\,dz,
 \qquad p\in\{1,2\}.
```

For each target its coefficient is $`C_{2,N}-C_{1/2,N}`$, where

``` math
 C_{\tau,N}=\frac{N b_{\tau,N}\tau^2}{2\pi}\sum_i\sum_{\text{two directions}}
 \int_0^\infty\big[(s/2-u)D_1-s D_2\big]\,dt .
```

The square of the gate enters through the diagonal hidden-weight term in the training Gram. When the two normal velocities point toward the face, a convex combination can keep a neuron on it. This is the sliding motion of a discontinuous vector field ([Filippov 1988](#ref-filippov1988)). During sliding, an admissible gate can be strictly between zero and one. Replacing $`g^2`$ by $`g`$ on that interval would change the coefficient.

<a id="manuscript--theorem-3.-target-dependence-and-pure-sliding"></a>

### Theorem 3. Target dependence and pure sliding

For the mixed target, along odd integers tending to infinity,

``` math
 \frac{\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)}{N}\longrightarrow L_{\mathrm{mix}},
 \qquad 0.53930430860<L_{\mathrm{mix}}<0.53930430862.
```

For the constant target,

``` math
 \kappa_{\mathrm{mir}}^{\mathrm{const}}(N)\longrightarrow \frac{21\pi^3}{800}
 \ \in\ (0.81391476285786,\,0.81391476285788),
 \qquad \frac{\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)}{N}\longrightarrow0 .
```

At each constant-target face, for either rate, either tangential direction and every physical scalar path family, the first moment vanishes while the second is strictly negative for almost every $`t>0`$. With $`\lambda=\lambda_{0,N}(\tau)`$ their exact values are

``` math
 D_1(t)=0,\qquad D_2(t)=-\frac{1-e^{-\lambda t}}{4N\lambda}.
```

The constant target therefore exhibits a positive paired bias even when the entire linear gate defect vanishes. In the mixed target the first harmonic changes the normal drive from one face to the next. The difference between target coefficients grows visible in the grid limit although their population-kernel predictions agree at every fixed grid. Both large-grid statements take the limit of the fixed-grid coefficients in [Theorem 2](#manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates). The interval for $`L_{\mathrm{mix}}`$ is a proved enclosure. The value 1.304715 quoted for $`N=3`$ is a numerical evaluation of a particular finite-grid face integral. [Coefficient limits and sliding moments](../formal/HeadlineReLU.lean)

<a id="manuscript--the-population-benchmark-on-the-circle"></a>

## The population benchmark on the circle

Consider two inputs separated by the shorter angle $`d\in[0,\pi]`$. A single readout derivative contributes the product of the two ReLU features to the tangent kernel. A hidden-weight derivative contributes the inner product of the inputs, multiplied by $`\tau a^2`$ and by the two gates. The factor $`1/m`$ from the gradients is canceled by the sum over the $`m`$ neurons. We can therefore calculate the population kernel from one Gaussian triple. Write $`U=w\cdot x(0)`$ and $`V=w\cdot x(d)`$. Since $`\mathbb E a^2=1`$, the required hidden-weight moment is determined by the probability that both projections are positive.

To compute the two moments, express $`w`$ in polar form as $`R x(\phi)`$. Its angle is uniform and independent of $`R`$, with $`\mathbb E R^2=2`$. The two active semicircles overlap in an arc of length $`\pi-d`$. For the feature product we integrate $`R^2\cos\phi\cos(\phi-d)`$ on that arc. For the gate product we integrate its indicator. This gives

``` math
 \mathbb E[U_+V_+]=\frac{\sin d+(\pi-d)\cos d}{2\pi},
 \qquad \mathbb P(U>0,V>0)=\frac{\pi-d}{2\pi}.
```

For unit inputs these are half the order-one and order-zero arc-cosine kernels, respectively ([Cho and Saul 2009](#ref-cho2009)). Adding $`\tau\cos d`$ times the second quantity to the first yields the angular kernel $`k_\tau(d)=[\sin d+(1+\tau)(\pi-d)\cos d]/(2\pi)`$. A frozen and a live neuron have the same initial derivatives away from zero projections, so this computation supplies the reference for both. [Gaussian moments and angular kernel](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleKernelIdentification.lean#L84)

Extend the kernel evenly around the circle and denote its complex Fourier coefficients by $`\widehat k_\tau(n)`$. Integration gives $`\widehat k_\tau(0)=(2+\tau)/\pi^2`$ and $`\widehat k_\tau(1)=(1+\tau)/8`$. At the grid nodes, harmonics whose frequencies differ by a multiple of $`N`$ take identical values. Consequently the sampled eigenvalue of mode $`j`$ is $`\lambda_{j,N}(\tau)=\sum_{n\equiv j\pmod N}\widehat k_\tau(n)`$. In particular, the denominator of $`b_{\tau,N}`$ includes every frequency in the zero residue class, while angular integration leaves just $`\widehat k_\tau(0)`$ in the numerator. Their combined weight in that residue class, relative to the zero coefficient, increases with the hidden rate, giving $`b_{1/2,N}>b_{2,N}`$. [Sampled spectrum](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleGridSpectrum.lean#L241) · [Strict rate ordering](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleFiniteCoefficient.lean#L184)

For example, on the three-point grid each row has one diagonal and two equal off-diagonal kernel values. If these values are $`D`$ and $`E`$, the constant vector has eigenvalue $`(D+2E)/3`$ and the first cosine has eigenvalue $`(D-E)/3`$. For the target $`1+\beta\cos u`$, the residual at node $`i`$ is therefore $`-e^{-\lambda_{0,3}t}-\beta\cos u_i\,e^{-\lambda_{1,3}t}`$ in the population flow. The cosine changes the residual that drives a neuron at a particular training face. Its contribution to the kernel circle mean sums to zero across the three nodes. [Three-node eigenvalues](../formal/N3RateData.lean#L12) · [Population residual](../formal/ReLUTargetModes.lean#L87)

The resulting endpoint means on this grid are approximately $`0.979688`$ at the slow rate and $`0.953114`$ at the fast rate, for either target. Multiplying their difference by nine gives a common benchmark $`c_3(\infty)\approx0.239159`$. Thus even the infinite-width predictor has a nonzero slow-minus-fast contrast. Subtracting the finite-network contrast from this value removes that zeroth-order rate effect and allows the response to moving gates to be measured on its own width scale. [Exact benchmark formula](../formal/HeadlineReLU.lean#L61) · [Numerical values](../experiments/kernel-reference.csv)

<a id="manuscript--relation-to-other-finite-width-calculations"></a>

## Relation to other finite-width calculations

For sufficiently smooth activations and under conditions on the training inputs, the neural tangent hierarchy gives a finite-time bound on the rate of change of the empirical tangent kernel. Its dependence on width is inverse-linear up to logarithmic factors ([Huang and Yau 2020](#ref-huang2020), Corollary 2.4). A related approach bounds the width exponents of correlation functions of network derivatives for polynomial activations. Numerical examples in the same study give different exponents for some of these correlations with piecewise-linear activations ([Aitken and Gur-Ari 2020](#ref-aitken2020), Theorem 1 and Table 1). These quantities concern the evolution of the kernel or the size of derivative correlations. Our observable averages the signed difference of two trained networks with a shared draw. Keeping the readout and hidden weights trainable in both ReLU models lets us isolate the contribution from gates that reach a training face. The constant target separates the first and second gate moments within that contribution.

The formal theorems use mirrored Gaussian initialization. The numerical experiments also compare independent Gaussian neurons, smooth and continuously differentiable activations, and leaky ReLU. Those comparisons measure how far the observed separation extends across models and initialization laws. The largest mirrored-network experiment measures a finite-width sequence and extrapolates its limit. Its sampling and integration uncertainties accompany the comparison with the coefficient.

The proofs use the Lean 4 theorem prover and the Mathlib library ([Moura and Ullrich 2021](#ref-demoura2021); [The mathlib Community 2020](#ref-mathlib2020)). The [statement audit](#statement-audit) gives the Lean declaration for each theorem and identifies the hypotheses on the initialization, dynamics and limits.

<a id="smooth-proof"></a>

## The inverse-width law

[Theorem 1](#manuscript--theorem-1.-smooth-activations-and-globally-frozen-relu-gates) compares the trained circle mean with two kernel predictions. First fix the initial draw. On an event of high probability, training changes the circle mean by at most order $`1/m`$ relative to the prediction of that draw’s initial kernel, with a prefactor that has bounded expectation. The initial kernel itself fluctuates on the scale $`1/\sqrt m`$. Its linear contribution disappears when we take the signed mean over draws. Together these estimates control $`S_m(t)=c_N(t)-s_m(t)`$. Fix an odd grid size $`N\ge3`$ and labels with $`Q_Ny=1`$. Both rate copies start from the same $`L=m/2`$ independent Gaussian triples and their reflections. In the smooth case $`\sigma\in C^3(\mathbb R)`$ has bounded first, second and third derivatives and both population Grams are positive definite.

<a id="smooth-proof--the-sample-kernel-along-gradient-flow"></a>

### The sample kernel along gradient flow

Fix one of the hidden learning rates $`\tau\in\{1/2,2\}`$. Write $`r_i(t)=f_t(x_i)-y_i`$, $`Y(t)=Q f_t`$ and $`\langle u,v\rangle_N=N^{-1}\sum_i u_i v_i`$. The tangent kernel $`K_t(x,x')`$ is the inner product of the two parameter gradients of $`f_t`$, with hidden coordinates weighted by $`\tau`$. Define the operator $`A_t`$ and row $`q_t`$ by
``` math
 (A_t v)_i=\frac1N\sum_j K_t(x_i,x_j)v_j,\qquad
 q_t v=\frac1N\sum_j Q_x K_t(x,x_j)v_j .
```
Differentiating the predictions along gradient flow gives $`\dot r=-A_t r`$ and $`\dot Y=-q_t r`$, with $`r(0)=-y`$ and $`Y(0)=0`$. The angular integral defining $`q_t`$ uses the same feature as the network. For globally frozen ReLU the feature at $`x`$ is $`\mathbf{1}_{\{w(0)\cdot x>0\}}\,w(t)\cdot x`$ throughout training and evaluation. The initial indicator is a constant when differentiating the parameter at time $`t`$. [Integrated readout equations](../formal/SmoothReadout.lean)

Choose $`\lambda>0`$ below the least eigenvalue of both population training operators. For frozen ReLU, positivity follows from the sampled circle spectrum. To obtain a gap along the trajectories, consider the contribution from pairs whose initial norm lies below a fixed cutoff. Each omitted pair contributes a positive semidefinite matrix to the full Gram, and as the cutoff increases the expected retained Gram tends entrywise to the population Gram. Choose a cutoff preserving a gap at both rates. The retained entries are bounded independent-pair averages. Concentration at each entry and a union bound over the two rates and $`N^2`$ entries give a common measurable event $`G_m`$ satisfying, for sufficiently large even $`m`$,
``` math
 \mathbb P(G_m^c)\le 4N^2e^{-bm}
```
for some $`b>0`$. All neurons still take part in the flow. [Bounded-neuron concentration](../formal/SmoothCoercivity.lean)

While the retained neurons stay in a fixed neighborhood of their initial parameters, their Gram, and hence the full Gram, has gap at least $`k=\lambda/4`$. The residual equation gives $`\|r(t)\|_N\le e^{-kt}\|y\|_N`$, with $`\|v\|_N^2=\langle v,v\rangle_N`$. Each retained neuron has speed at most $`Cm^{-1/2}\|r(t)\|_N`$ there. Its integrated displacement is therefore too small to reach the boundary when $`m`$ is large. This proves the gap and decay estimates for all time on $`G_m`$. The remaining neurons satisfy an integrable speed bound with a prefactor depending on their own initial norm. Each parameter thus converges. By continuity of the predictions, $`\lim_{t\to\infty}r(t)=0`$ gives interpolation of every training label. [Continuation and interpolation](../formal/SmoothInterpolation.lean)

To see why the kernel moves only at second order, write $`J(a,w)=(-a,w)`$. A single-neuron kernel contribution at $`x,x'`$ is a product of feature values plus $`\tau a^2`$ times the inner product of their hidden gradients. Both terms are even under $`J`$. For any prescribed residual, $`J`$ preserves the readout velocity and reverses the hidden velocity. The resulting first variation of the kernel changes sign. The two variations therefore cancel for every value of the shared residual, including the evolving residual of the actual network. Integration over a query angle preserves the identity. [Mirrored first variations](../formal/MirrorParity.lean)

For a smooth activation, Taylor expansion along the parameter displacements uses the bounds on $`\sigma',\sigma'',\sigma'''`$. With frozen gates each feature is linear in its current hidden vector. In either case, the pair remainder carries two powers of $`m^{-1/2}\int\|r\|_N\,dt`$. Let $`M_d=L^{-1}\sum_{j=1}^L(1+\|p_j(0)\|_\infty)^d`$ for the independent triples $`p_j(0)`$. On $`G_m`$ the resulting uniform bounds on $`\|A_t-A_0\|`$ and $`\|q_t-q_0\|`$ are $`CM_4/m`$. To pass from these operator estimates to $`Y`$, put $`p=q_0A_0^{-1}`$. Then
``` math
 \frac{d}{dt}(Y-pr)=-(q_t-pA_t)r.
```
The integrand on the right vanishes at initialization because $`pA_0=q_0`$. Integrating and comparing $`r`$ with $`-e^{-tA_0}y`$ by variation of constants gives
``` math
 \left|Y(t)-q_0\int_0^t e^{-sA_0}y\,ds\right|
 \le \frac C m(1+M_2)M_4.
```
The same estimate holds at the endpoint, with predictor $`q_0A_0^{-1}y`$. The $`M_2`$ factor bounds the initial row in $`p`$. Gaussian moments bound the expectation of $`(1+M_2)M_4`$ uniformly in width. [Moving-kernel comparison](../formal/SmoothGoodDynamics.lean)

<a id="smooth-proof--from-a-single-draw-to-the-signed-mean"></a>

### From a single draw to the signed mean

Write $`\Phi_t(A,q)=q\int_0^t e^{-sA}y\,ds`$ and $`\Phi_\infty(A,q)=qA^{-1}y`$. The sample pair $`(A_0,q_0)`$ is the mean of $`L`$ independent contributions. Its difference $`\Delta`$ from the population pair $`(A^*,q^*)`$ has mean zero and $`\mathbb E\|\Delta\|^2\le C/L`$. On $`G_m`$, expand $`\Phi_t`$ at $`(A^*,q^*)`$. The linear term is a bounded functional of $`\Delta`$ and the remainder is at most $`C\|\Delta\|^2`$, uniformly in $`t`$. At the endpoint this follows from the inverse identity. At finite time it follows by applying variation of constants twice and integrating the exponentially decaying kernels. The full expectation of the linear term is zero. Its integral on $`G_m`$ equals minus its integral on $`G_m^c`$, which Cauchy–Schwarz bounds by $`C L^{-1/2}\Pr(G_m^c)^{1/2}`$. Thus even the restricted signed mean differs from the population prediction, weighted by $`\Pr(G_m)`$, by at most $`C/m`$. [Static Taylor estimate](../formal/SmoothStaticTaylor.lean)

Rotational invariance makes the population angular row constant and the constant vector an eigenvector of $`A^*`$. Thus each population prediction depends on $`y`$ only through $`Q_Ny=1`$. Their slow-minus-fast difference, multiplied by $`N^2`$, gives $`c_N(t)`$. Combining the two comparisons at $`t=\infty`$ and dividing by $`\Pr(G_m)\ge 1/2`$ gives $`|c_N(\infty)-s_{m\mid G_m}(\infty)|\le C/m`$. The conditioning uses the same event at both rates. [Population slope](../formal/SmoothPopulationSlope.lean) · [Two-rate expectation](../formal/SmoothGoodMean.lean)

At finite time we can also integrate over exceptional draws. The decrease in loss bounds the integral of the squared parameter speed, weighting hidden velocities by $`1/\tau`$. Since $`f_0=0`$, the initial loss is deterministic. Cauchy–Schwarz therefore bounds the Euclidean parameter displacement through time $`t`$ by $`C\sqrt t`$. The first-derivative bound and the initial Gaussian moments give a root-mean-square bound $`C(1+t)`$ for the error in the two-rate prediction. Its integral on $`G_m^c`$ has magnitude at most $`C(1+t)e^{-bm/2}`$, which is at most $`C'/m`$ for $`0\le t\le e^{bm/4}`$. Increasing the constant to cover the finitely many smaller widths proves the unconditional bound on this entire window for every $`L\ge1`$. [Energy estimate](../formal/SmoothEnergy.lean) · [Finite-time law](../formal/SmoothBiasTheorem.lean)

<a id="smooth-proof--finite-parameter-length-for-frozen-and-live-relu"></a>

### Finite parameter length for frozen and live ReLU

For the frozen endpoint we need a bound on exceptional draws that is uniform in elapsed time. The same argument will give an endpoint for every live ReLU trajectory in [Theorem 2](#manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates). Rescale $`v_j=w_j/\sqrt\tau`$ and let $`\nu=\big(\sum_j(\dot a_j^2+\|\dot v_j\|^2)\big)^{1/2}`$. The loss $`\ell=\|r\|_2^2/(2N)`$ satisfies $`-\dot\ell=\nu^2`$ almost everywhere. To control the length $`\int_0^\infty\nu\,dt`$, we estimate the speed near the finitely many loss values at which it can approach zero.

Group the hidden vectors by their signs on the training nodes, keeping zero projections as a separate sign. The regular circle grid has at most $`4N+1`$ patterns, counting sectors, rays and the origin. At almost every time an absolutely continuous scalar projection has derivative zero on its zero set. Hence the live hidden velocity is tangent to its current stratum, including at times spent on a face. Let $`U_g`$ have orthonormal columns spanning this tangent space, $`b_j=U_g^\top v_j`$, and let $`B_g`$ send $`b_j`$ to the vector of active training projections of $`\sqrt\tau U_g b_j`$. For frozen training the group is the initial mask and the hidden tangent space is the full plane. In both cases,
``` math
 \dot a_j=-\frac{\langle B_gb_j,r\rangle}{N\sqrt m},
 \qquad U_g^\top\dot v_j=-\frac{a_j B_g^\top r}{N\sqrt m}.
```
These identities hold almost everywhere, allowing changes of stratum and simultaneous zeros. They preserve $`a_j^2-\|v_j\|^2`$. [Physical tangent equations](../formal/StrataDynamics.lean) · [Circle patterns](../formal/StrataPalette.lean)

Let $`A_g=(\sum_{j\in g}a_j^2)^{1/2}`$ and $`F_g=B_g\sum_{j\in g}a_jb_j/\sqrt m`$. The equations give $`A_g\|B_g^\top r\|_2\le N\sqrt m\,\nu`$ and $`|\langle r,F_g\rangle|\le N A_g\nu`$. Balance also gives $`\|F_g\|_2\le M A_g`$ whenever $`A_g\le1`$, with $`M`$ controlled by the initial parameters. If $`0<\nu<1`$, divide $`[1/4,3/8]`$ into $`G+1`$ equal intervals, where $`G`$ is the number of group indices. For some $`p`$ and $`d=1/[8(G+1)]`$, every amplitude is either at least $`\nu^p`$ (a strong group) or at most $`\nu^{p+d}`$ (a weak group). Let $`S`$ be the sum of the ranges of $`B_g`$ for the strong groups and put $`r_*=-P_{S^\perp}y`$. Only finitely many $`S`$ occur. The force bound controls $`\|P_Sr\|_2`$ by a multiple of $`\nu^{1-p}`$. The weak groups have total output of order $`\nu^{p+d}`$. The constants here may depend on width and initial size. [Amplitude separation](../formal/StrataGap.lean)

For a weak group with $`B_g^\top r_*\ne0`$, finiteness supplies a positive lower bound on this nonzero force. At sufficiently small speed $`r`$ is close enough to $`r_*`$ that $`A_g=O(\nu)`$ for every such group. The other weak outputs are orthogonal to $`r_*`$. Writing $`e=r-r_*`$ and $`W`$ for the sum of all weak outputs gives $`e=P_Sr+P_{S^\perp}W`$. In the resulting square identity the mixed term $`\langle P_Sr,W\rangle`$ is $`O(\nu^{1+d})`$. The bounds on $`\langle r,F_g\rangle`$ control the other terms, with the $`O(\nu)\|e\|_2`$ term absorbed into the square. Together they give $`|\ell-\|r_*\|_2^2/(2N)|\le K\nu^{1+d}`$. Each possible level thus produces an integrable power $`|\ell-c|^{-1/(1+d)}`$ in the length integral because, wherever $`\nu>0`$, $`\nu\,dt=-d\ell/\nu`$. Above the small-speed cutoff, dissipation bounds length directly by the initial loss divided by that cutoff. [Finite levels and gradient bound](../formal/StrataProjection.lean) · [Integration against loss decrease](../formal/StrataLength.lean)

Return to the original parameters $`\theta=(a_j,w_j)_{j=1}^m`$ and put $`B=1+m+\|\theta(0)\|_\infty`$. The force constant $`N\sqrt m`$ and the weak-group bound $`M`$ are at most $`CB^2`$. The initial loss is at most $`CB^6`$. The reciprocal of the small-speed cutoff is at most $`CB^8`$, and the coefficient of the integrable power is at most $`CB^{12}`$. Together these estimates bound the total weighted length by $`CB^{18}`$. Each coordinate converges and its terminal magnitude is at most $`CB^{18}`$ after adjusting $`C`$ for the fixed rate. The network output is quadratic in parameter size, so $`m\le B`$ gives an absolute terminal circle mean at most $`CB^{37}`$. Here $`C`$ can depend on $`N,y,\tau`$. Gaussian moments now bound the frozen endpoint in root mean square by a polynomial in $`m`$. Its integral over $`G_m^c`$ is $`O(1/m)`$, giving the unconditional signed endpoint estimate. The length argument supplies convergence at every initialization. Interpolation on $`G_m`$ follows from the earlier residual estimate. [Physical length and endpoint](../formal/StrataEndpoint.lean) · [Frozen endpoint moments](../formal/FrozenEndpointMoment.lean)

<a id="smooth-proof--a-smooth-activation-with-a-nonintegrable-endpoint"></a>

### A smooth activation with a nonintegrable endpoint

On three nodes take $`y_i=1+\cos(2\pi i/3)`$. The example uses a central smooth bump of positive mass and disjoint bumps at $`R_k=1000\cdot10^k`$. Near $`R_k`$ the activation is affine with height $`\delta_k=e^{-R_k^4}`$ and slope $`\delta_k^3`$. Fixed smooth cutoffs bound every derivative uniformly. Open sets of hidden vectors, each of positive Gaussian probability, activate the central bump at just one of the three nodes, giving a positive definite population Gram. [Activation](../formal/ActivationBands.lean) · [Gram witness](../formal/CounterPopulationGram.lean)

At width $`m=6b`$, $`b\ge8`$, assign $`b`$ mirrored pairs to each node. A Gaussian box places their hidden vectors near $`R_kx_i`$ and bounds their initial readout weights. On this box the three training groups decouple, stay in their affine bands and converge to interpolating endpoints. At both rates the final readout weights reach scale $`\delta_k^{-1}`$. The fast rate increases the hidden radius farther, by an amount bounded below at fixed width. At radius $`\rho`$ the angular density of a fixed projection $`u`$ is $`1/(\pi\sqrt{\rho^2-u^2})`$. Its decrease in $`\rho`$ makes the circle average of the central bump decrease. The earlier bumps reinforce that decrease and the current bump perturbs its derivative by only $`O(\delta_k)`$. Accounting for the difference in terminal readout weights leaves a slow-minus-fast circle contrast at least $`c_m/(\delta_kR_k^2)`$. The boxes have mass at least $`c'_m e^{-C_mR_k^2}`$. Summing over $`k`$ gives an infinite integral of the positive part on convergent, interpolating draws. This smooth activation satisfies both the finite-time and conditional endpoint laws. Its unconditional endpoint contrast is nonintegrable. [Radial estimate](../formal/CounterRadialDrop.lean) · [Signed Gaussian endpoint](../formal/SmoothCounterexampleLink.lean)

<a id="relu-proof"></a>

## The moving-gate coefficient

The difference between live and frozen ReLU comes from a thin strip around each training face. On the event estimated below, a neuron of bounded initial size moves by $`O(m^{-1/2})`$. Away from these strips its mirrored partner cancels the first variation. Within a strip, a switch from zero to one at $`x_i`$ changes the single-neuron derivative with respect to $`w_j`$ by $`a_jx_i`$, an order-one jump for a typical readout weight. The corresponding jump in the network output Jacobian is $`a_jx_i/\sqrt m`$. A fraction of order $`m^{-1/2}`$ of the neurons start within reach of a face. [Theorem 2](#manuscript--theorem-2.-signed-endpoint-law-for-moving-relu-gates) computes their signed contribution to the final circle mean. [Theorem 3](#manuscript--theorem-3.-target-dependence-and-pure-sliding) evaluates it for the constant and mixed targets.

<a id="relu-proof--localization-for-the-two-rate-copies"></a>

### Localization for the two rate copies

Fix an odd grid size $`N\ge3`$, a hidden rate $`\tau\in\{1/2,2\}`$ and labels $`y_i=1+\beta\cos(2\pi i/N)`$ with $`\beta\in\{0,1\}`$. Put $`m=2L`$ and $`\epsilon=m^{-1/2}`$. The $`L`$ independent Gaussian triples $`(a_j,w_j)`$ give the initial pairs $`(a_j,w_j),(-a_j,w_j)`$. At either rate the network starts from zero, so the grid residual $`r=f|_{\mathrm{grid}}-y`$ starts from $`-y`$. As in the proof of [Theorem 1](#manuscript--theorem-1.-smooth-activations-and-globally-frozen-relu-gates), $`Y`$ denotes the circle mean, $`A_t`$ the grid tangent Gram divided by $`N`$, and $`q_t`$ the corresponding angular row divided by $`N`$. With the hidden contribution weighted by $`\tau`$, the flow satisfies $`\dot r=-A_t r`$ and $`\dot Y=-q_t r`$ almost everywhere.

On a training hyperplane, a gate can take any value in $`[0,1]`$ compatible with the actual velocity. A measurable representative of the gates exists for each measurable global Clarke flow. The same representative occurs in both Jacobians that form the Gram. This matters on a sliding interval, where a fractional gate can persist for positive time. The output chain rule still holds there because an absolutely continuous normal coordinate has zero derivative almost everywhere on its zero set.

At initialization the population Gram $`A^*`$ is circulant. Let $`\lambda_{0,N},\lambda_{1,N}`$ be its constant and first cosine eigenvalues at the chosen rate. Its residual is $`r^*(t)=-e^{-tA^*}y`$. The population angular row satisfies $`q^*=pA^*`$, where $`p=b_{\tau,N}\mathbf 1^\top/N`$ and $`b_{\tau,N}=(2+\tau)/(\pi^2\lambda_{0,N})`$. Thus $`py=b_{\tau,N}`$ is the population endpoint prediction for either target.

The gap of $`A^*`$ has a direct geometric explanation. If a linear combination of the hidden tangent features vanished, crossing the boundary of node $`i`$ would change it by its $`i`$th coefficient times $`x_i`$. On an odd grid distinct nodes have distinct boundary lines. Subtracting the values on neighboring sectors forces every coefficient to vanish. The spectral bound gives a contraction rate $`\gamma_N>0`$ common to both copies. While $`\int_0^t\|r(s)\|_N\,ds`$ stays bounded, Gronwall’s inequality bounds the displacement of neuron $`j`$ or its partner by $`C_N\epsilon R_j`$, where $`R_j=(a_j^2+\|w_j\|^2)^{1/2}`$. A gate at $`x_i`$ can therefore change only for draws in the initial strip $`E_i=\{|w\cdot x_i|\le C_N\epsilon R\}`$.

For $`0\le\rho\le1`$, the direction of a three-dimensional standard Gaussian is uniform and independent of its radius, so $`\mathbb E[R^{2k}\mathbf1_{|w\cdot x_i|\le\rho R}]=\rho\,\mathbb E[R^{2k}]`$. Concentration of the $`L`$ independent triples controls the sample energy, the energy in every strip and both initial Grams on one event. With initial Gram tolerance of order $`m^{-1/4}`$, its complement has probability $`O_D(m^{-D})`$ for every fixed $`D`$. On the event the changes of gates and parameters perturb the initial Gram by at most $`C_N\epsilon`$. The gap persists at large width, so $`\|r(t)\|_N\le\|y\|_Ne^{-\gamma_Nt}`$. Integration keeps the accumulated residual strictly below the bound used to estimate displacement. This closes the argument for all time. At fixed confidence one may instead take initial Gram tolerance of order $`\epsilon`$. Variation of constants and the residual equation then give $`\|r-r^*\|_\infty+\|\dot r-\dot r^*\|_{L^\infty}=O_p(\epsilon)`$ in time, with derivatives taken almost everywhere. [Localization and residual tracking](../formal/ReLUUniformTracking.lean)

<a id="relu-proof--centering-the-initial-kernel"></a>

### Centering the initial kernel

First remove the fluctuation already present at initialization. On the localization event put $`p_m=q_0A_0^{-1}`$ and $`Z_m=p_m y`$. Integrating $`\dot Y-p_m\dot r`$ gives the exact identity
``` math
 Y(T)-Z_m=p_mr(T)-\int_0^T (\delta q_t-p_m\delta A_t)r(t)\,dt,
 \qquad \delta q_t=q_t-q_0,\quad \delta A_t=A_t-A_0 .
```
The linear term in $`p_m-p`$ is $`(q_0-pA_0)(A^*)^{-1}`$. It has mean zero because $`q^*=pA^*`$. The remainder is $`(q_0-pA_0)(A_0^{-1}-(A^*)^{-1})`$. On the localization event the empirical inverse is bounded, and both initial fluctuations, $`q_0-q^*`$ and $`A_0-A^*`$, have second moments of order $`1/m`$. The restricted signed expectation of $`Z_m-py`$ is therefore $`O_N(1/m)`$. Only the centered linear term is needed on the omitted draws, so this estimate requires no moments of the empirical inverse there. [Static centering](../formal/ReLUStaticCentering.lean)

On a fixed interval $`[0,T]`$, replacing $`p_m,r`$ by $`p,r^*`$ in the drift integral costs $`o(\epsilon)`$ in restricted mean. The localization estimate bounds $`\delta A_t/\epsilon`$ uniformly. The angular row requires care near $`w=0`$. Before network scaling, the circle mean of one unit is $`a\|w\|/\pi`$, whose hidden derivative contains $`w/\|w\|`$. A majorant for the scaled row increment is the empirical mean of $`C_N(R^2+R^3/\|w\|)`$ over the initial pairs. The planar Gaussian density of $`\|w\|`$ vanishes linearly at zero, so this quantity has uniformly bounded moments of each order $`1\le p'<2`$. This controls errors from both small hidden radii and large initial parameters.

Away from the strips and the radial origin, evaluate the parameter force at the initial pair using its shared, actual residual. The readout displacements agree to first order, and the two hidden displacements are opposites to first order. The terms linear in these displacements cancel in the readout part of the Gram, in the fixed-gate change of the hidden part, and in the angular row. For example, the angular row contains $`\tau a^2[w\cdot x_i]_+/(\pi\|w\|)`$ before the grid normalization. Its numerator vanishes on the marked face, and the radial majorant controls its increment across that face. Thus the entire moving angular row contributes $`o(\epsilon)`$ in mean on each bounded time interval.

If a changed gate is multiplied by the change in a squared readout, the displacement costs one factor of $`\epsilon`$ and the strip another. Two distinct strips likewise have weighted mass $`O_N(\epsilon^2)`$. Their normals span the plane, so simultaneous membership forces $`\|w\|\le C_N\epsilon |a|`$ for small $`\epsilon`$. What survives at first order is the change of one training gate in the hidden part of the Gram, multiplied by the initial squared readout. [Two-face estimate](../formal/ReLUBulkExpectation.lean) · [Angular-row cancellation](../formal/ReLURadialMean.lean)

<a id="relu-proof--normal-motion-at-one-training-face"></a>

### Normal motion at one training face

At node $`i`$ fix either of the two tangent orientations. All neighboring gates $`g_l^0`$, $`l\ne i`$, are fixed by that orientation. Define the ambient and self velocities by
``` math
 u=-\frac1N\sum_{l\ne i}g_l^0(x_i\cdot x_l)r_l^*,\qquad s=-\frac{r_i^*}{N}.
```
Measure signed normal distance in units of $`\epsilon\tau|a|`$, where $`a`$ is the initial readout weight. The two members of a pair start at the same normalized position $`z`$. Let $`X_+,X_-`$ be reference paths for the members with positive and negative initial readouts, respectively. Their scalar equations are $`\dot X_\pm=\pm(u+s g_\pm)`$, with gate zero on the left, one on the right, and in $`[0,1]`$ at zero. For almost every fixed initial mark, the actual normal velocities on a bounded time interval agree with these one-sided fields up to an error tending uniformly to zero on the localization event. This follows from the exact normal equation by bounding the change in the readout weight and the deviation of the residual from $`r^*`$.

Put $`h=\mathbf1_{z>0}`$ and $`D_k(t)=\int_{\mathbb R}(g_+^k+g_-^k-2h)\,dz`$ for $`k=1,2`$. The diagonal Gram entry changes with the square of the gate. In the off-diagonals only one factor changes. The sum of the other active directions projected onto $`x_i`$ equals $`-1/2`$ on either tangent, by reflection of the regular polygon. Summing the diagonal and both off-diagonal contributions against $`p`$ and $`r^*`$ gives the face integrand $`(s/2-u)D_1-sD_2`$. For the finite-time score there is an alternative expression. At each initial label its time integral, before integrating over $`z`$, equals
``` math
 (2h-1)\int_0^T (u+s h)\,dt-\tfrac12\bigl(|X_+(T)|-|X_-(T)|\bigr).
```
To see this, use $`g_\pm\dot X_\pm=d[X_\pm]_+/dt`$ almost everywhere and $`|X|=2[X]_+-X`$. The physical formula with perturbed velocities has an error bounded by a constant times $`T`$ times their uniform error. In particular, convergence of the two terminal moduli suffices even when squared gates have extended intervals of fractional values. [Time-integrated gate identity](../formal/ReLUCanonicalPrimitive.lean)

The one-sided velocities are combinations of $`e^{-\lambda_{0,N}t}`$ and $`e^{-\lambda_{1,N}t}`$. Each nonzero combination changes sign at most once, giving at most three intervals of fixed sign configuration. When both fields point across the face, integrating the incoming speed determines the crossing time, and integrating the outgoing speed gives the remaining travel. Strict accumulated travel between two bracket times keeps the crossing stable under a small velocity error. On an inward interval, integrating the two one-sided bounds controls capture and the position of every trapped label. On an outward interval, a particle starting a positive distance from the face retains its side. For the mixed target at $`N\ge5`$, the centered ambient field $`u+s/2`$ has the sign of its first-harmonic coefficient. After reflection to make this coefficient positive, one side has strictly positive speed and the other can switch sign only once. For the fast three-node rate, the eigenvalue ordering reverses and a through interval can precede an outward interval. A path lying exactly on the face at this switch traces back, by integration of the incoming field, to one initial label. Excluding this label leaves a positive distance to the repeller, which persists under small perturbations. Contributions from arbitrarily short neighborhoods of switch times are controlled by the bounded speeds. This gives convergence for almost every initial label on each nonresonant face, including cases with a zero speed at an interval endpoint. There is one simultaneous reversal for which the endpoint modulus needs additional information from the network.

<a id="relu-proof--release-at-a-common-zero-on-three-nodes"></a>

### Release at a common zero on three nodes

For the mixed target on three nodes the two reflected labels are both $`1/2`$. Write $`a_0=\lambda_{0,3}`$, $`a_1=\lambda_{1,3}`$. Their common population residual is $`R_*(t)=-e^{-a_0t}+e^{-a_1t}/2`$. At $`\tau=1/2`$, $`a_0>a_1`$ and this residual has a simple zero at $`t_*=\log(2)/(a_0-a_1)`$. On each of the two resonant oriented faces only the reflected neighbor $`l`$ contributes to $`u`$ at the marked node $`i`$. The exact left and right fields are $`c(t)r_l(t)`$ and $`-c(t)(2r_i(t)-r_l(t))`$, where $`c(t)=a_j(t)/(6|a_j(0)|)`$. For the negative-readout branch $`c(t)`$ tends to $`-1/6`$. This branch experiences attraction before the zero and repulsion after it. The scalar inclusion by itself permits a captured particle to remain at zero after the reversal.

The finite network separates the two residual signals. Put $`v=e_1-e_2`$. Up to $`t_*`$ the preceding comparison determines the positions for almost every initial label, including those captured by the face. Expand $`v^\top r(t_*)/\epsilon`$ by variation of constants as $`\Xi_L+E_L`$. Here $`\Xi_L`$ is the fluctuation of the initial Gram tested against $`e^{-a_1(t_*-t)}v`$ and $`r^*(t)`$, with the minus sign from $`\dot r=-A_t r`$. The product of kernel and residual errors vanishes after scaling. The remaining term in $`E_L`$ tests the moving Gram against a time-dependent weight. On each branch its gate terms reduce to the change in normal velocity and the change in normal velocity times the gate, relative to fixed gates. Their primitives are the changes in position and positive part of position, up to the branch sign. Integration by parts transfers the derivative to the smooth weight. This needs no division by $`s`$, including when $`s=0`$. The resulting position integrals converge by the same Gaussian layer argument used below. Reflection exchanging nodes 1 and 2 preserves that average and reverses $`v`$, so the projected moving contribution vanishes. Hence $`E_L\to0`$ in probability for every measurable finite-network selection.

To estimate the probability that $`\Xi_L`$ lies in a short interval, choose the sector on which node 1 is the only active node. Its Gaussian angular mass is $`1/6`$. Except on an event of probability at most $`2e^{-L/288}`$, this sector contains at least $`L/12`$ draws. Condition on the hidden weights and on the readouts outside an even subset of these draws of size proportional to $`L`$. Each remaining readout square enters $`\Xi_L`$ with the same coefficient, proportional to
``` math
 -\frac{\tau}{3L\epsilon}\int_0^{t_*} e^{-a_1(t_*-t)}R_*(t)\,dt>0 .
```
The sum of two independent standard Gaussian squares is exponential with rate $`1/2`$. Grouping the unconditioned readouts in pairs therefore gives an Erlang sum with density bounded by $`O(L^{-1/2})`$. Its common coefficient has magnitude comparable to $`L^{-1/2}`$, so the scaled sum has bounded conditional density. Averaging over the conditioning, including the exceptional count, gives $`\Pr(|\Xi_L|\le\delta)\le C\delta+2e^{-L/288}`$. For the actual residual, enlarge the static interval by $`\delta`$ and add $`\Pr(|E_L|>\delta)`$. This step allows arbitrary dependence between $`E_L`$ and the readouts in the Erlang sum. [Conditional small-ball bound](../formal/ReLUResonanceProbability.lean)

On a fixed neighborhood of $`t_*`$, both exact residual signals are strictly increasing with probability tending to one, by the derivative tracking estimate. Each has a unique root within $`O_p(\epsilon)`$ of $`t_*`$. If the roots coincide, then $`r_i-r_l`$ vanishes there. Its derivative is $`O_p(\epsilon)`$ on that neighborhood, because the population difference is identically zero. Thus a coincident root requires $`v^\top r(t_*)/\epsilon`$ to lie in a shrinking interval, an event of vanishing probability by the small-ball bound. A single measurable event excludes common roots on both reflected faces. For an initial label strictly inside the trapped interval, the integrated incoming speed exceeds its initial distance before $`t_*`$. Its physical branch therefore reaches zero by the first root for all sufficiently large retained widths. Between the roots the exact fields have the same strict direction. The particle moves to one side by the second root and remains on that side on the subsequent outward interval. This holds even for a gap too small to admit a uniform lower bound. Either order of roots gives the same limiting modulus at $`T>t_*`$, namely $`\int_{t_*}^T R_*(t)\,dt/6`$. The exit side can depend on the draw. The two endpoints of the initial trapped interval have zero label measure. [Physical root separation](../formal/ReLUThreeFluctuation.lean) · [Outgoing modulus](../formal/ReLUTrappedModulus.lean)

<a id="relu-proof--the-gaussian-layer-and-the-infinite-time-endpoint"></a>

### The Gaussian layer and the infinite-time endpoint

At each face the rescaled empirical measure assigns mass $`1/(L\epsilon)`$ per initial triple. Use coordinates $`(a,b_0,v_0)`$ at a face, where $`b_0`$ is the tangential coordinate and $`v_0=(w\cdot x_i)/\epsilon`$. The mean measure has density $`\varphi(\epsilon v_0)\,dv_0`$ times independent standard Gaussian laws in $`a,b_0`$, with $`\varphi`$ the standard normal density. At fixed $`v_0`$ the normal density tends to $`\varphi(0)`$. For a bounded, compactly supported test the variance is $`O((L\epsilon)^{-1})`$. The actual gate score also depends on the rest of the sample. For almost every fixed mark, the path estimates apply uniformly over retained samples and particles with that mark, since any violating sequence would contradict the deterministic path comparison. On compact sets the layer mass has bounded second moment, so Cauchy–Schwarz controls the mean lost on the excluded root event. For the remaining tails, membership in a contributing strip implies $`|v_0|\le C_N(1+|a|+|b_0|)`$ at large width. The score is bounded by $`C_{N,T}(1+|a|+|b_0|)^2`$. Integration in $`v_0`$ leaves a finite Gaussian third moment. This majorant also controls marks with small $`|a|`$ or $`|b_0|`$. Removing the cutoffs gives convergence in mean with the original sample dependence.

The weight per pair is $`\tau a^2/2`$ and the change $`v_0=\tau|a|z`$ supplies the normal Jacobian. Since $`\varphi(0)\mathbb E|a|^3/2=1/\pi`$, each of the two equally likely orientations has weight $`\tau^2/(2\pi)`$. The resulting single-copy coefficient, with the prescribed $`N^2`$ output scaling, is
``` math
 C_{\tau,N}=\frac{N b_{\tau,N}\tau^2}{2\pi}
 \sum_i\sum_{\mathrm{orientations}}\int_0^\infty
 \big[(s/2-u)D_1-sD_2\big]dt .
```
To pass to this improper integral, first keep the observation cutoff $`T`$ fixed. On the localization event exponential residual decay and the integrable row majorant bound the expected remaining scaled drift by $`C_N e^{-\gamma_NT}`$. On its complement we use the all-seed endpoint bound. Gaussian moments give a root-mean-square bound of order $`L^{38}`$ for the unscaled contrast. The localization failure probability can be taken $`O(L^{-80})`$, so the omitted expectation tends to zero even after multiplication by $`\sqrt{2L}`$. Letting width and then $`T`$ tend to infinity gives $`\sqrt m\,S_m\to C_{2,N}-C_{1/2,N}`$. The order of subtraction follows from $`S_m=c_N-N^2\mathbb E(Y_{1/2}-Y_2)`$. [Measured node limit](../formal/ReLUNodeLimit.lean) · [Unconditional endpoint law](../formal/HeadlineReLUComplete.lean)

<a id="relu-proof--evaluating-the-two-targets"></a>

### Evaluating the two targets

For the constant target write $`a=\lambda_{0,N}(\tau)`$. All nodes have the same residual $`-e^{-at}`$. The neighboring projections sum to $`-1/2`$ at either tangent, so $`s=e^{-at}/N`$ and $`u=-s/2`$. In the sliding clock $`Q_N^{\mathrm{clock}}(t)=\int_0^t s(v)\,dv`$, the two speeds of the inward branch are $`1/2`$ on the left and $`-1/2`$ on the right. By clock time $`q`$ it has captured initial labels in $`[-q/2,q/2]`$. The gate on the trapped mass is $`1/2`$, since zero velocity requires $`-s/2+sg=0`$. The outward branch preserves its initial binary gate almost everywhere in the label. On the left half of the captured interval the linear gate increases by $`1/2`$, and on the right half it decreases by $`1/2`$. Thus $`D_1=0`$. The squared-gate changes are $`1/4`$ and $`-3/4`$, respectively, giving $`D_2=-q/4<0`$. These identities hold at every positive time for the explicit sliding representative and almost every positive time for every admissible family.

Thus each oriented face contributes $`\int_0^\infty s(t)Q_N^{\mathrm{clock}}(t)\,dt/4=1/(8N^2a^2)`$, since the terminal clock is $`1/(Na)`$. There are two equal contributions at each of $`N`$ nodes. Multiplying their sum by the projection and Gaussian factor $`N b_{\tau,N}\tau^2/(2\pi)`$ gives
``` math
 C_{\tau,N}=\frac{\tau^2 b_{\tau,N}}{8\pi a^2}
           =\frac{\tau^2 k_0(\tau)}{8\pi a^3},
 \qquad k_0(\tau)=\frac{2+\tau}{\pi^2}.
```
The discrete constant-mode eigenvalue includes the Fourier coefficients of the circle kernel at multiples of the grid size. Bounding these alias terms gives $`\lambda_{0,N}(2)\le(5/2)\lambda_{0,N}(1/2)`$. The numerator $`\tau^2 k_0(\tau)`$ increases by a factor $`128/5`$ between the two rates, whereas $`a^3`$ increases by a factor at most $`(5/2)^3`$. This proves strict positivity of the difference at every odd grid. As $`N`$ grows, $`a\to k_0(\tau)`$, so the two coefficients tend to $`\pi^3/32`$ and $`\pi^3/200`$ in fast and slow order. Their difference is $`21\pi^3/800\in(0.81391476285786,0.81391476285788)`$. The constant-target coefficient remains positive while its ratio to $`N`$ tends to zero. [Physical face sum](../formal/KappaConstLimit.lean#L245) · [Discrete rate comparison](../formal/KappaPositive.lean#L135)

For the mixed target let $`c_i=\cos\theta_i`$, $`\theta_i=2\pi i/N`$, and write $`a=\lambda_{0,N}(\tau)`$ and $`b=\lambda_{1,N}(\tau)`$. Now $`Ns=e^{-at}+c_i e^{-bt}`$. The ambient velocity involves the active half of the polygon. On the positive angular offsets its sums of $`\cos\theta`$, $`\cos^2\theta`$ and $`\sin\theta\cos\theta`$ equal $`-1/2`$, $`(N-2)/4`$ and $`-\tan(\pi/N)/4`$. Reversing orientation changes the last sign. Adding half the self velocity consequently gives
``` math
 U_i=u+s/2=e^{-bt}C_i,\qquad
 C_i=\tfrac14\big[c_i\pm N^{-1}\tan(\pi/N)\sin\theta_i\big].
```
The speeds on the two sides are $`U_i-s/2`$ and $`U_i+s/2`$. When $`a\ge b`$, write $`M_i=\max(|c_i|,|1+c_i|)`$. Then $`N|s|\le M_i e^{-bt}`$, since $`e^{-(a-b)t}`$ stays in $`[0,1]`$. Thus $`|C_i|>M_i/(2N)`$ ensures that both fields keep the sign of $`C_i`$ throughout training. [Half-polygon sums](../formal/FaceGeometry.lean#L29)

On a face satisfying this crossing criterion with $`C_i>0`$, the positive branch carries initially negative labels to the right over a label interval of length $`\int_0^t u`$, while the negative branch carries initially positive labels to the left over an interval of length $`\int_0^t(u+s)`$. Crossing occurs at most once on each branch. The gates are binary except at crossing, so $`D_1=D_2=-\int_0^t s`$. Reflection gives the opposite sign for $`C_i<0`$. The remaining integrand is $`-U_iD_1`$. Write $`V_i`$ for $`N`$ times its time integral at the chosen orientation, using the full face integrand for faces that can slide. On every face satisfying the strict inequality,
``` math
 V_i=|C_i|\,[H_\tau+c_i J_\tau],\qquad
 H_\tau=\frac1{b(a+b)},\qquad J_\tau=\frac1{2b^2}.
```
Indeed, $`N\int_0^t s=(1-e^{-at})/a+c_i(1-e^{-bt})/b`$. Integrating these terms against $`e^{-bt}`$ yields $`H_\tau`$ and $`J_\tau`$. If the strict inequality fails, both side speeds have magnitude at most $`(|C_i|+M_i/(2N))e^{-bt}`$. Only labels within its integrated travel distance can change gate. Their interval length bounds $`|D_1|`$, and $`0\le g(1-g)\le1/4`$ bounds $`D_1-D_2`$. These estimates bound the contribution of every sliding history on the remaining faces. [Regular value and travel bound](../formal/KappaLargeGrid.lean#L208)

For $`N\ge99`$, the signed estimate uses the actual discrete rates before taking an angular limit. Put $`A_N=4b_{2,N}H_2-b_{1/2,N}H_{1/2}/4`$ and $`B_N=4b_{2,N}J_2-b_{1/2,N}J_{1/2}/4`$. Interval bounds on the sampled eigenvalues give $`A_N\ge10`$ and $`0\le B_N\le12`$. For each node and orientation, the difference between the weighted fast and slow values $`4b_{2,N}V_i^{\mathrm{fast}}-b_{1/2,N}V_i^{\mathrm{slow}}/4`$ and $`|c_i|(A_N+B_N c_i)/4`$ has magnitude at most $`[80(1-c_i^2)+7]/N`$. This uses the exact crossing expression wherever it applies, the travel bound elsewhere, and $`|C_i-c_i/4|\le1/(4N)`$. On the grid $`\sum_i c_i=0`$ and $`\sum_i c_i^2=N/2`$, so the summed error is at most 47 per orientation. For $`|c|\le1`$, the inequalities $`|c|\ge c^2`$ and $`|c|c\ge c-1/4`$ imply $`|c|(A_N+B_N c)\ge10c^2+B_N c-3`$. The leading sum is therefore at least $`N/2`$ per orientation, which exceeds 47 throughout this range. [Weighted face error](../formal/KappaFaceBounds.lean#L84) · [Signed grid sum](../formal/GridMixedSign.lean#L70)

On the smaller odd grids from 7 through 97, rational interval arithmetic encloses both discrete eigenvalues and both oriented speeds at each node. Where the speed interval proves the strict crossing inequality, the certificate evaluates the crossing formula. At other nodes it encloses the whole travel bound. After summation the fast lower endpoint exceeds the slow upper endpoint by more than $`0.11684`$ in units of $`\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)/N`$. Three and five nodes require closer use of their face histories. At three nodes reflection pairs the six oriented faces into three types. For the sign bound the proof integrates the fast oblique crossing up to time 5 and the two slow inward faces up to time 20. Exponentially decaying travel bounds cover their later histories, including either release direction on the resonant face. At five nodes the inward fields at the two weak fast faces determine the captured label lengths up to time 12. This gives the lower bound needed to sum them with the other three faces. Reflection covers the opposite orientation in both grids. These comparisons prove strict positivity. Numerical quadrature of the mixed three-node paired coefficient gives $`1.304715`$. [Finite-grid margin](../formal/FiniteKappaRange.lean#L76) · [Three-node transport](../formal/N3KappaTransport.lean#L30) · [Five-node sign](../formal/N5KappaPositive.lean#L156)

Finally, dividing the two oriented sums by $`2\pi N`$ gives the normalized mixed coefficient. The preceding estimate places it within $`47/(\pi N)`$ of
``` math
 \frac1{4\pi N}\sum_i |c_i|(A_N+B_N c_i).
```
The grid mean of $`|c_i|`$ tends to $`2/\pi`$, since the integral of $`|\cos\theta|`$ over a circle is $`4`$. The grid mean of $`|c_i|c_i`$ tends to zero by antipodal cancellation in the circle integral. The sampled rates are grid averages of the angular kernel and its product with cosine. On the folded interval $`0\le\theta\le\pi`$ the kernel equals $`[\sin\theta+(1+\tau)(\pi-\theta)\cos\theta]/(2\pi)`$, and the circle mean uses $`d\theta/\pi`$. For the constant mode the sine term integrates to 2 and integration by parts gives $`\int_0^\pi(\pi-\theta)\cos\theta\,d\theta=2`$. For the first mode the sine–cosine term integrates to zero. Reflection about $`\pi/2`$ gives $`\int_0^\pi(\pi-\theta)\cos^2\theta\,d\theta=\pi^2/4`$. These integrals yield $`a=(2+\tau)/\pi^2`$ and $`b=(1+\tau)/8`$, with $`b_{\tau,N}\to1`$. Thus each rate contributes $`\tau^2/[2\pi^2 b(a+b)]`$ to the limiting fast-minus-slow expression. Substitution yields
``` math
 \frac{128}{96+9\pi^2}-\frac{32}{120+9\pi^2}
 \;\in\;(0.53930430860,\,0.53930430862).
```
Rational upper and lower bounds on $`\pi`$, applied separately to the two decreasing fractions, give the displayed enclosure. The width limit was taken at each fixed grid before this angular limit. [Finite-grid error](../formal/KappaGridLimit.lean#L84) · [Certified enclosure](../formal/KappaPositive.lean#L102)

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

<div id="ref-cho2009" class="csl-entry">

Cho, Youngmin, and Lawrence K. Saul. 2009. “Kernel Methods for Deep Learning.” *Advances in Neural Information Processing Systems* 22. <https://proceedings.neurips.cc/paper/2009/hash/5751ec3e9a4feab575962e78e006250d-Abstract.html>.

</div>

<div id="ref-clarke1990" class="csl-entry">

Clarke, Frank H. 1990. *Optimization and Nonsmooth Analysis*. Society for Industrial; Applied Mathematics. <https://doi.org/10.1137/1.9781611971309>.

</div>

<div id="ref-conn2026" class="csl-entry">

Conn, Zach. 2026. *Steering a Network’s Inductive Bias with the Hidden-Layer Learning Rate*. Manuscript. <https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/paper/paper-reader.md>.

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

<div id="ref-mathlib2020" class="csl-entry">

The mathlib Community. 2020. “The Lean Mathematical Library.” *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs*, 367–81. <https://doi.org/10.1145/3372885.3373824>.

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

The tables give the hypotheses and quantifiers for each result. Each link in a table points to the start of the cited declaration. Names beginning with `Headline`, `Smooth`, `ReLU`, `ActivationBands` or `CounterModel` belong to the namespace `CircleFiniteWidth`. All other names below are fully qualified. The ledger gives the full identifier and axiom dependencies for each declaration. [Declaration ledger](../formal/verification-1b/declarations.tsv) · [Kernel replay receipt](../formal/verification-1b/receipt.json)

<a id="statement-audit--shared-experiment-and-notation"></a>

### Shared experiment and notation

| Paper quantity | Lean declaration and interpretation |
|----|----|
| Grid and averages | [CircleFiniteMesh.angle <span class="source-locator">(FiniteKappaMesh.lean:18)</span>](../formal/FiniteKappaMesh.lean#L18) gives $`u_i=2\pi i/N`$ for $`0\le i<N`$. [MirrorParity.circleGrid <span class="source-locator">(MirrorParity.lean:40)</span>](../formal/MirrorParity.lean#L40) gives $`x_i=(\cos u_i,\sin u_i)`$. [HeadlineSmooth.gridMean <span class="source-locator">(HeadlineSmooth.lean:23)</span>](../formal/HeadlineSmooth.lean#L23) is $`Q_N y=N^{-1}\sum_i y_i`$. [CircleStrataPalette.circleReadout <span class="source-locator">(StrataPalette.lean:337)</span>](../formal/StrataPalette.lean#L337) uses $`Qf=(2\pi)^{-1}\int_0^{2\pi} f(u)\,du`$. |
| Width, seed and two copies | [SmoothCoercivity.samples <span class="source-locator">(SmoothCoercivity.lean:19)</span>](../formal/SmoothCoercivity.lean#L19) takes $`L`$ independent draws from [SmoothCoercivity.gaussianParam <span class="source-locator">(SmoothCoercivity.lean:223)</span>](../formal/SmoothCoercivity.lean#L223), the product of three standard normals. [MirrorParity.reflect_apply <span class="source-locator">(MirrorParity.lean:48)</span>](../formal/MirrorParity.lean#L48) pairs $`(a,w)`$ with $`(-a,w)`$. [ReLUExperiment.Physical <span class="source-locator">(ReLUExperiment.lean:26)</span>](../formal/ReLUExperiment.lean#L26) uses the same initial state at both rates. [SmoothKernelMotion.kick <span class="source-locator">(SmoothKernelMotion.lean:17)</span>](../formal/SmoothKernelMotion.lean#L17) is $`1/\sqrt{2L}`$ with total width $`m=2L`$. [MirrorParity.mirrored_initial_output <span class="source-locator">(MirrorParity.lean:276)</span>](../formal/MirrorParity.lean#L276) gives $`f_0=0`$ for every input. [ReLUMirroredLocalization.mirror_gridR <span class="source-locator">(ReLUMirroredLocalization.lean:52)</span>](../formal/ReLUMirroredLocalization.lean#L52) gives the initial training residual $`-y`$. |
| Network, residual and training time | [MirrorParity.residual <span class="source-locator">(MirrorParity.lean:411)</span>](../formal/MirrorParity.lean#L411) sums both mirror branches with prefactor $`m^{-1/2}`$ and subtracts the training label, giving $`r_i=f(x_i)-y_i`$. [CircleStrataEndpoint.physical_loss <span class="source-locator">(StrataEndpoint.lean:47)</span>](../formal/StrataEndpoint.lean#L47) gives $`\ell=\sum_i r_i^2/(2N)`$. [MirrorParity.field <span class="source-locator">(MirrorParity.lean:74)</span>](../formal/MirrorParity.lean#L74) includes the negative sign and $`1/N`$. [SmoothBias.rate <span class="source-locator">(SmoothBias.lean:28)</span>](../formal/SmoothBias.lean#L28) sets the hidden rate to $`1/2`$ or $`2`$. The readout rate is one. |
| Readout and sign | [CircleStrataPalette.queryFeature <span class="source-locator">(StrataPalette.lean:329)</span>](../formal/StrataPalette.lean#L329) uses either live ReLU or the initial mask at the query angle in $`Y_{\tau,m}(t)=Qf_{\theta_\tau(t)}`$. [SmoothBias.paired <span class="source-locator">(SmoothBias.lean:32)</span>](../formal/SmoothBias.lean#L32) takes $`N^2(Y_{1/2,m}-Y_{2,m})`$. [HeadlineSmooth.gaussianSlope <span class="source-locator">(HeadlineSmooth.lean:43)</span>](../formal/HeadlineSmooth.lean#L43) and [ReLUExperiment.slope <span class="source-locator">(ReLUExperiment.lean:65)</span>](../formal/ReLUExperiment.lean#L65) integrate this contrast to give $`s_m`$. [HeadlineSmooth.shortfall_eq <span class="source-locator">(HeadlineSmooth.lean:62)</span>](../formal/HeadlineSmooth.lean#L62) and [ReLUExperiment.shortfall <span class="source-locator">(ReLUExperiment.lean:69)</span>](../formal/ReLUExperiment.lean#L69) give $`S_m=c_N-s_m`$. |
| Population operator | [SmoothStaticAtom.assemble <span class="source-locator">(SmoothStaticAtom.lean:38)</span>](../formal/SmoothStaticAtom.lean#L38) includes the grid normalization $`1/N`$. [SmoothPopulationSlope.population_circulant <span class="source-locator">(SmoothPopulationSlope.lean:123)</span>](../formal/SmoothPopulationSlope.lean#L123) identifies the cyclic symmetry of the expected kernel. [CircleSmoothStatic.residual_deriv <span class="source-locator">(SmoothStaticTaylor.lean:179)</span>](../formal/SmoothStaticTaylor.lean#L179) and [CircleSmoothStatic.residual_zero <span class="source-locator">(SmoothStaticTaylor.lean:190)</span>](../formal/SmoothStaticTaylor.lean#L190) give $`\dot r^*=-A^* r^*`$ with initial condition $`r^*(0)=-y`$. |
| Population reference | [SmoothPopulationSlope.constantRate <span class="source-locator">(SmoothPopulationSlope.lean:152)</span>](../formal/SmoothPopulationSlope.lean#L152) and [SmoothPopulationSlope.constantRow <span class="source-locator">(SmoothPopulationSlope.lean:156)</span>](../formal/SmoothPopulationSlope.lean#L156) give $`\lambda_{0,N}(\tau)`$, the constant-mode eigenvalue of the normalized training operator, and $`k_0(\tau)`$, the constant angular row entry before grid normalization. [SmoothPopulationSlope.populationSlope <span class="source-locator">(SmoothPopulationSlope.lean:208)</span>](../formal/SmoothPopulationSlope.lean#L208) gives $`b_{\tau,N}=k_0(\tau)/\lambda_{0,N}(\tau)`$ at the endpoint. [SmoothPopulationSlope.finite_slope_formula <span class="source-locator">(SmoothPopulationSlope.lean:285)</span>](../formal/SmoothPopulationSlope.lean#L285) adds the factor $`1-e^{-\lambda_{0,N}(\tau)t}`$ at finite time. [HeadlineSmooth.populationReference <span class="source-locator">(HeadlineSmooth.lean:26)</span>](../formal/HeadlineSmooth.lean#L26) applies the same signed two-rate contrast to the population slopes. |

<a id="statement-audit--theorem-1.-smooth-activations-and-globally-frozen-relu-gates"></a>

### Theorem 1. Smooth activations and globally frozen ReLU gates

| Hypothesis or conclusion | Lean declaration and quantifiers |
|----|----|
| Activation, grid and labels | [HeadlineSmooth.smooth_law <span class="source-locator">(HeadlineSmooth.lean:183)</span>](../formal/HeadlineSmooth.lean#L183) fixes odd $`N\ge3`$ and arbitrary $`y`$ with $`Q_N y=1`$. It assumes $`\sigma\in C^3(\mathbb R)`$, [HeadlineSmooth.boundedDerivatives <span class="source-locator">(HeadlineSmooth.lean:116)</span>](../formal/HeadlineSmooth.lean#L116) and [HeadlineSmooth.positiveGram <span class="source-locator">(HeadlineSmooth.lean:80)</span>](../formal/HeadlineSmooth.lean#L80). One constant bounds $`\lvert\sigma(0)\rvert`$ and the suprema of $`\lvert\sigma^{(j)}\rvert`$ for $`j=1,2,3`$. The Gram condition is strict positivity of the Rayleigh form of [SmoothStaticAtom.populationAtom <span class="source-locator">(SmoothStaticAtom.lean:223)</span>](../formal/SmoothStaticAtom.lean#L223) at both rates. |
| Physical models | [SmoothStaticAtom.Model.site <span class="source-locator">(SmoothStaticAtom.lean:27)</span>](../formal/SmoothStaticAtom.lean#L27) and [MirrorParity.globalFrozen <span class="source-locator">(MirrorParity.lean:408)</span>](../formal/MirrorParity.lean#L408) define the frozen feature at input $`x`$ as $`\mathbf 1_{w(0)\cdot x>0}\,w(t)\cdot x`$. Both layers train. [HeadlineSmooth.physical <span class="source-locator">(HeadlineSmooth.lean:36)</span>](../formal/HeadlineSmooth.lean#L36) certifies the smooth or frozen parameter paths that enter the Gaussian mean. |
| Finite observation times | [HeadlineSmooth.finiteTimeLaw <span class="source-locator">(HeadlineSmooth.lean:122)</span>](../formal/HeadlineSmooth.lean#L122) gives $`c>0`$, $`C\ge0`$ such that for every $`L>0`$ and every deterministic $`0\le t\le e^{cm}`$, one has $`\lvert c_N(t)-s_m(t)\rvert\le C/m`$. The constants may depend on the fixed problem. Increasing $`C`$ gives one positive upper bound for the finite-time and endpoint estimates. |
| Conditional endpoint | [HeadlineSmooth.conditionalEndpointLaw <span class="source-locator">(HeadlineSmooth.lean:140)</span>](../formal/HeadlineSmooth.lean#L140) gives $`b>0`$, $`C\ge0`$ and, for every sufficiently large $`L`$, one measurable $`G`$ common to both rates with $`\Pr(G^c)\le4N^2e^{-bm}`$ and $`\Pr(G)\ge1/2`$. For [HeadlineSmooth.conditionalSlope <span class="source-locator">(HeadlineSmooth.lean:47)</span>](../formal/HeadlineSmooth.lean#L47), the paired integral on $`G`$ divided by $`\Pr(G)`$, the bound is $`\lvert c_N(\infty)-s_{m\mid G}(\infty)\rvert\le C/m`$. [HeadlineSmooth.interpolates <span class="source-locator">(HeadlineSmooth.lean:128)</span>](../formal/HeadlineSmooth.lean#L128) specifies parameter and angular-readout convergence and zero limiting training residual for every seed in $`G`$ at both rates. |
| Unconditional frozen endpoint | [HeadlineSmooth.frozen_law <span class="source-locator">(HeadlineSmooth.lean:195)</span>](../formal/HeadlineSmooth.lean#L195) proves the preceding two conclusions and [HeadlineSmooth.unconditionalEndpointLaw <span class="source-locator">(HeadlineSmooth.lean:150)</span>](../formal/HeadlineSmooth.lean#L150) for every fixed odd $`N\ge3`$ and mean-one target. The latter bound is $`C/m`$ on the whole Gaussian law for every positive $`L`$. [HeadlineSmooth.frozen_every_seed <span class="source-locator">(HeadlineSmooth.lean:209)</span>](../formal/HeadlineSmooth.lean#L209) identifies the endpoint as the actual readout limit for every seed. |
| Polynomial bound used at exceptional seeds | [CircleStrataEndpoint.live_clarke_endpoint <span class="source-locator">(StrataEndpoint.lean:485)</span>](../formal/StrataEndpoint.lean#L485) and [CircleStrataEndpoint.frozen_clarke_endpoint <span class="source-locator">(StrataEndpoint.lean:500)</span>](../formal/StrataEndpoint.lean#L500) hold for each $`N>0`$, target and $`\tau>0`$, with a width-independent $`C>0`$ for all positive widths, initial states and admissible paths of the given model. With $`B=1+m+\lVert\theta(0)\rVert_\infty`$ from [CircleStrataEndpoint.radius <span class="source-locator">(StrataEndpoint.lean:20)</span>](../formal/StrataEndpoint.lean#L20), [CircleStrataEndpoint.PhysicalEndpoint <span class="source-locator">(StrataEndpoint.lean:388)</span>](../formal/StrataEndpoint.lean#L388) bounds total length in the $`(a,w/\sqrt\tau)`$ metric and limiting parameter sup norm by $`CB^{18}`$, and absolute limiting circle readout by $`CB^{37}`$. [ReLUExperiment.endpoint_rms <span class="source-locator">(ReLUExperiment.lean:89)</span>](../formal/ReLUExperiment.lean#L89) controls the live contrast in Gaussian mean square. |
| Smooth endpoint counterexample | [HeadlineSmooth.sharpness <span class="source-locator">(HeadlineSmooth.lean:217)</span>](../formal/HeadlineSmooth.lean#L217) uses [ActivationBands.sigma <span class="source-locator">(ActivationBands.lean:28)</span>](../formal/ActivationBands.lean#L28), $`N=3`$, and [CounterModel.target <span class="source-locator">(CounterModel.lean:16)</span>](../formal/CounterModel.lean#L16). The activation and every derivative are bounded, the Gram is strictly positive, and both the finite and conditional endpoint laws hold. For $`m=6b`$, $`b\ge8`$, both rates interpolate and converge on [SmoothCounterexampleLink.rare <span class="source-locator">(SmoothCounterexampleLink.lean:165)</span>](../formal/SmoothCounterexampleLink.lean#L165). On this measurable set the positive part of the slow-minus-fast contrast has infinite integral. The full signed contrast is nonintegrable. |

<a id="statement-audit--theorem-2.-signed-endpoint-law-for-moving-relu-gates"></a>

### Theorem 2. Signed endpoint law for moving ReLU gates

| Hypothesis or conclusion | Lean declaration and quantifiers |
|----|----|
| Physical selections | [ReLUClarkeExperiment.Selection <span class="source-locator">(ReLUClarkeExperiment.lean:20)</span>](../formal/ReLUClarkeExperiment.lean#L20) specifies mirrored start, seed measurability at each nonnegative time, coordinatewise absolute continuity on compact time intervals, and the rate-weighted Clarke inclusion almost everywhere along every seed path. [ReLUClarkeExperiment.exists_selection <span class="source-locator">(ReLUClarkeExperiment.lean:34)</span>](../formal/ReLUClarkeExperiment.lean#L34) proves existence for all widths and labels. The selection may depend on the entire sample and on the rate. |
| Endpoints over the full Gaussian law | [ReLUClarkeExperiment.every_seed_endpoint <span class="source-locator">(ReLUClarkeExperiment.lean:55)</span>](../formal/ReLUClarkeExperiment.lean#L55) identifies the angular output limit of each copy, and [ReLUClarkeExperiment.integrable_contrast <span class="source-locator">(ReLUClarkeExperiment.lean:61)</span>](../formal/ReLUClarkeExperiment.lean#L61) gives an integrable signed contrast for every positive pair count. [HeadlineReLU.populationReference_eq <span class="source-locator">(HeadlineReLU.lean:61)</span>](../formal/HeadlineReLU.lean#L61) gives the common reference $`c_N=N^2(b_{1/2,N}-b_{2,N})`$ with $`k_0(\tau)=(2+\tau)/\pi^2`$. The sampled rates in [CircleFiniteMesh.rate0 <span class="source-locator">(FiniteKappaMesh.lean:21)</span>](../formal/FiniteKappaMesh.lean#L21) use a grid average. |
| Two signed limits | [HeadlineReLU.mixed_endpoint <span class="source-locator">(HeadlineReLUComplete.lean:23)</span>](../formal/HeadlineReLUComplete.lean#L23) takes $`y_i=1+\cos u_i`$ and [HeadlineReLU.constant_endpoint <span class="source-locator">(HeadlineReLUComplete.lean:33)</span>](../formal/HeadlineReLUComplete.lean#L33) takes $`y_i=1`$. For each fixed odd $`N\ge3`$ and every sequence of measurable selections, $`\sqrt{2L}\,S_{2L}(N)\to\kappa(N)`$ as $`L\to\infty`$. Here both $`S_{2L}`$ and its reference are evaluated at $`t=\infty`$. For each finite network the readout limit as training time tends to infinity is taken first. |
| Positivity and separation | [HeadlineReLU.coefficient_limits <span class="source-locator">(HeadlineReLU.lean:175)</span>](../formal/HeadlineReLU.lean#L175) gives strict positivity of both endpoint coefficients at every odd $`N\ge3`$. [HeadlineReLU.separation <span class="source-locator">(HeadlineReLUComplete.lean:44)</span>](../formal/HeadlineReLUComplete.lean#L44) gives $`m S_m(N)\to+\infty`$ for each target and every such selection. [HeadlineReLU.coupled_law <span class="source-locator">(HeadlineReLUComplete.lean:19)</span>](../formal/HeadlineReLUComplete.lean#L19) packages the two physical limits, their signs, the grid-size limits and the sliding witness. |
| Scalar normal paths | [ReLUTargetModes.raw <span class="source-locator">(ReLUTargetModes.lean:28)</span>](../formal/ReLUTargetModes.lean#L28) has the sign $`r^*=f^*-y`$. [ReLUFacePrimitive.ambient <span class="source-locator">(ReLUFacePrimitive.lean:24)</span>](../formal/ReLUFacePrimitive.lean#L24) and [ReLUFaceOrientation.tangentGate <span class="source-locator">(ReLUFaceOrientation.lean:20)</span>](../formal/ReLUFaceOrientation.lean#L20) give the off-node $`u`$ and $`g_l^0`$. With $`s=-r_i^*/N`$, [ReLUTargetModes.physical_sides <span class="source-locator">(ReLUTargetModes.lean:100)</span>](../formal/ReLUTargetModes.lean#L100) identifies the inactive and active velocities $`u`$ and $`u+s`$. [CircleKappaLargeGrid.PathFamily <span class="source-locator">(KappaPathTrace.lean:24)</span>](../formal/KappaPathTrace.lean#L24) supplies the shared initial label $`z`$ and the two signed paths with velocities $`\pm(u+s g_\pm)`$. |
| Projected integrand | [ReLUFaceContraction.paired_face <span class="source-locator">(ReLUFaceContraction.lean:91)</span>](../formal/ReLUFaceContraction.lean#L91) gives the physical kernel contraction with the off-node gates fixed. [CircleKink.projectedFace <span class="source-locator">(ClarkeKink.lean:201)</span>](../formal/ClarkeKink.lean#L201) is $`(s/2-u)D_1-sD_2`$. In [CircleKappaGate.projected <span class="source-locator">(KappaGateEnvelope.lean:18)</span>](../formal/KappaGateEnvelope.lean#L18) the centered velocity is $`U=u+s/2`$ by [ReLUFaceOrientation.mixed_velocity <span class="source-locator">(ReLUFaceOrientation.lean:212)</span>](../formal/ReLUFaceOrientation.lean#L212), so $`-UD_1+s(D_1-D_2)`$ is precisely the displayed integrand. |
| Mixed-target coefficient | [ReLUHeadlinePrefix.Mesh <span class="source-locator">(ReLUHeadlinePrefix.lean:28)</span>](../formal/ReLUHeadlinePrefix.lean#L28) indexes the two tangent orientations at each training node. [ReLUHeadlinePrefix.scale <span class="source-locator">(ReLUHeadlinePrefix.lean:26)</span>](../formal/ReLUHeadlinePrefix.lean#L26) and [ReLUHeadlinePrefix.flux <span class="source-locator">(ReLUHeadlinePrefix.lean:31)</span>](../formal/ReLUHeadlinePrefix.lean#L31) give the factor $`N b_{\tau,N}\tau^2/(2\pi)`$ and time integrand for [ReLUHeadlinePrefix.singleEndpoint <span class="source-locator">(ReLUHeadlinePrefix.lean:38)</span>](../formal/ReLUHeadlinePrefix.lean#L38). [ReLUHeadlinePrefix.pairedPrefix <span class="source-locator">(ReLUHeadlinePrefix.lean:87)</span>](../formal/ReLUHeadlinePrefix.lean#L87) uses the shortfall sign, $`C_{2,N}-C_{1/2,N}`$. [ReLUMixedCanonical.kappaMixed <span class="source-locator">(ReLUMixedCanonical.lean:111)</span>](../formal/ReLUMixedCanonical.lean#L111) multiplies [CircleFiniteMesh.normalizedKappa <span class="source-locator">(MixedTransport.lean:32)</span>](../formal/MixedTransport.lean#L32) by $`N`$ on odd grids $`N\ge3`$. [ReLUMixedCanonical.realizes <span class="source-locator">(ReLUMixedCanonical.lean:114)</span>](../formal/ReLUMixedCanonical.lean#L114) identifies its value on each pair of selected scalar path families. |
| Slow three-node resonance | [HeadlineReLU.common_split_event <span class="source-locator">(HeadlineReLUComplete.lean:58)</span>](../formal/HeadlineReLUComplete.lean#L58) excludes coincident roots near the population crossing on one event of probability tending to one. [ReLUSymmetricRelease.slow_center_release_tracking <span class="source-locator">(ReLUSymmetricRelease.lean:239)</span>](../formal/ReLUSymmetricRelease.lean#L239) identifies the immediately released limiting modulus for almost every label. [ReLUImmediate.flux_unique <span class="source-locator">(ReLUImmediate.lean:149)</span>](../formal/ReLUImmediate.lean#L149) gives the same projected response whichever outgoing side is selected. |

<a id="statement-audit--theorem-3.-target-dependence-and-pure-sliding"></a>

### Theorem 3. Target dependence and pure sliding

| Quantity or conclusion | Lean declaration and scope |
|----|----|
| Constant-target coefficient | [CircleConstKappa.single <span class="source-locator">(KappaConstLimit.lean:29)</span>](../formal/KappaConstLimit.lean#L29) and [CircleKink.constantCoeff <span class="source-locator">(ClarkeKink.lean:205)</span>](../formal/ClarkeKink.lean#L205) give $`C_{\tau,N}=\tau^2 b_{\tau,N}/(8\pi\lambda_{0,N}(\tau)^2)`$. [CircleConstKappa.paired <span class="source-locator">(KappaConstLimit.lean:32)</span>](../formal/KappaConstLimit.lean#L32) gives $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)=C_{2,N}-C_{1/2,N}`$. [CircleConstKappa.physical_paired <span class="source-locator">(KappaConstLimit.lean:284)</span>](../formal/KappaConstLimit.lean#L284) identifies this formula with the actual face integrals. |
| Gate moments | [CircleKappaGate.initGate <span class="source-locator">(KappaGateEnvelope.lean:11)</span>](../formal/KappaGateEnvelope.lean#L11) gives $`h(z)=\mathbf1_{z>0}`$. [CircleKappaGate.D <span class="source-locator">(KappaGateEnvelope.lean:16)</span>](../formal/KappaGateEnvelope.lean#L16) integrates [CircleKappaGate.traceDensity <span class="source-locator">(KappaGateEnvelope.lean:13)</span>](../formal/KappaGateEnvelope.lean#L13), namely $`g_+^p+g_-^p-2h`$, against Lebesgue measure in the initial scalar label $`z`$. |
| Clock and quantifier in time | For the constant target put $`a=\lambda_{0,N}(\tau)`$ and $`Q_N^{\mathrm{clock}}(t)=(1-e^{-at})/(Na)`$, given by [CircleKink.constantClock <span class="source-locator">(ClarkeKink.lean:550)</span>](../formal/ClarkeKink.lean#L550). For the explicit sliding representative, [CircleConstKappa.constant_defects <span class="source-locator">(KappaConstLimit.lean:94)</span>](../formal/KappaConstLimit.lean#L94) gives $`D_1=0`$ and $`D_2=-Q_N^{\mathrm{clock}}(t)/4<0`$ at every $`t>0`$. [CircleKink.moment <span class="source-locator">(ClarkeKink.lean:168)</span>](../formal/ClarkeKink.lean#L168) uses exponent $`p+1`$ internally. For every admissible oriented family, [HeadlineReLU.pure_sliding <span class="source-locator">(HeadlineReLU.lean:165)</span>](../formal/HeadlineReLU.lean#L165) gives the same values for Lebesgue-almost-every $`t>0`$ at each node, orientation and benchmark rate. |
| Large-grid limit for the mixed target | [HeadlineReLU.odd_ratio_tendsto <span class="source-locator">(HeadlineReLU.lean:71)</span>](../formal/HeadlineReLU.lean#L71) takes $`N\to\infty`$ through odd integers after the width limit at fixed grid. [CircleKappa.continuumPaired <span class="source-locator">(KappaPositive.lean:45)</span>](../formal/KappaPositive.lean#L45) subtracts the two single-rate limits, each evaluated by [CircleKappa.continuumCoeff_eq <span class="source-locator">(KappaPositive.lean:83)</span>](../formal/KappaPositive.lean#L83). [CircleKappa.continuumPaired_enclosure <span class="source-locator">(KappaPositive.lean:102)</span>](../formal/KappaPositive.lean#L102) proves $`0.53930430860<\lim\kappa_{\mathrm{mir}}^{\mathrm{mix}}(N)/N<0.53930430862`$. |
| Large-grid limit for the constant target | [CircleConstKappa.paired_limit <span class="source-locator">(KappaConstLimit.lean:316)</span>](../formal/KappaConstLimit.lean#L316) gives $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)\to21\pi^3/800`$ and [CircleConstKappa.normalized_limit <span class="source-locator">(KappaConstLimit.lean:324)</span>](../formal/KappaConstLimit.lean#L324) gives $`\kappa_{\mathrm{mir}}^{\mathrm{const}}(N)/N\to0`$. [CircleConstKappa.enclosure <span class="source-locator">(KappaConstLimit.lean:327)</span>](../formal/KappaConstLimit.lean#L327) places the limiting constant strictly between $`0.81391476285786`$ and $`0.81391476285788`$. The constant-coefficient formulas have these limits through all natural numbers. The physical endpoint theorems concern odd grids. |
