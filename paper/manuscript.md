# Moving ReLU Gates Break the $O(1/m)$ Finite-Width Bias Law: A Machine-Checked Separation

**Author** Zach Conn

**Abstract.** Two networks start from the same weights, train on the same data, and differ only in the learning rate of the hidden layer. How accurately does the infinite-width tangent kernel predict the difference between their means on the circle? On every fixed odd grid of at least three points, mirrored Gaussian initialization gives an $O(1/m)$ signed bias over exponentially long training windows for $C^3$ activations with bounded first three derivatives and positive definite population Grams. Globally freezing the ReLU gates gives the same bound at infinite time. Allowing those gates to move gives a strictly positive $m^{-1/2}$ correction at the endpoint, for both a constant target and a constant plus its first cosine harmonic. The result holds for every measurable selection of global Clarke flows. The constant target isolates sliding along an activation boundary. Adding the cosine changes how the coefficient scales with grid size. We prove all three results in Lean 4. On the three-point grid, a prespecified extrapolation from finite networks with up to 2,147,483,648 neurons gives 1.304832 for the mixed-target coefficient, compared with a face-integral calculation of 1.304715.

## Introduction

Fitting a grid of points on the circle leaves room for different predictions on the arcs between them. One way to measure the difference is to train two copies of the same network, move the hidden weights twice as fast in one copy and half as fast in the other, then integrate each fitted function over the entire circle. Earlier work computed this difference for the population tangent kernel and compared its predictions with finite networks at a common training horizon [@conn2026]. Here we ask how much the kernel overpredicts or underpredicts the two-rate difference after averaging over networks of width $m$.

There are two sources of error. Sampling finitely many initial neurons gives a random tangent kernel. Training then changes that kernel through the motion of those same neurons. A mirrored initialization cancels the initial output and lets us study both effects in a network whose weights still move. We compare a trainable model with fixed activation regions to one with moving regions. The two ReLU models agree at initialization, including their tangent kernels almost surely. Their expected endpoint predictions approach the common infinite-width reference at different rates.

The sign matters in this experiment. Errors in opposite directions can cancel in the mean, while two copies with a shared seed can fluctuate together. A bound on the distance between a network trajectory and its kernel trajectory leaves both effects unresolved. The observable below fixes the order of subtraction and takes the expectation over the paired copies. This permits a direct test of whether the leading change due to gate motion survives averaging over the initial weights.

From the perspective of machine learning theory, this experiment directly tests whether finite-width perturbation theories built for smooth networks transfer to ReLU networks. In the infinite-width Neural Tangent Kernel (NTK) limit [@jacot2018], gradient flow reduces to lazy training around the initial linearization [@chizat2019]. Systematic finite-width expansions—including the neural tangent hierarchy [@huang2020], Feynman-diagrammatic asymptotics [@dyer2020], and effective field theories of deep learning [@roberts2022]—treat departure from lazy training as an analytic series in inverse width $1/m$. Antisymmetrical (mirrored) initialization [@zhang2020] eliminates the random initial output and cancels first-order kernel drift, so for smooth activations the signed finite-width bias obeys an $O(1/m)$ law. Our theorems prove that moving ReLU gates break this $O(1/m)$ law unconditionally to $\Theta(m^{-1/2})$: non-differentiable activation boundaries and Filippov sliding generate a sign-definite, target-dependent macroscopic bias strictly larger than any $1/m$ smooth expansion permits, even within standard NTK parameterization.

## The paired learning-rate experiment

Write $x(u)=(\cos u,\sin u)$ and take $x_j=x(u_j)$ at $u_j=2\pi j/N$, $0\le j<N$. The circular and grid averages are

$$
Qh=\frac{1}{2\pi}\int_0^{2\pi} h(x(u))\,du,
\qquad Q_N h=\frac{1}{N}\sum_{j=0}^{N-1}h(x_j).
$$

We use the same $Q_N$ for the mean of a vector of grid labels $y=(y_j)$. Throughout the three theorems, $N\ge3$ is odd and $Q_Ny=1$. The network has no biases. Its output, training residual, and loss are

$$
 f_\theta(x)=\frac{1}{\sqrt m}\sum_{k=1}^m a_k\sigma(w_k\cdot x),
 \qquad r_j=f_\theta(x_j)-y_j,\qquad
 \mathcal L(\theta)=\frac{1}{2N}\sum_{j=0}^{N-1}r_j^2 .
$$

Draw $L$ independent triples $(a_k,w_k)$ from the standard Gaussian law on $\mathbb R\times\mathbb R^2$. Append $L$ partners $(-a_k,w_k)$ to obtain total width $m=2L$. This is the two-layer form of antisymmetrical initialization [@zhang2020]. The initial output is zero for every input, so $r(0)=-y$. Each training copy uses all $2L$ neurons and the same draw. Both train the readouts at rate one. The hidden rate is $\tau=1/2$ in the slow copy and $\tau=2$ in the fast copy. Away from activation boundaries the equations are $\dot a_k=-\partial_{a_k}\mathcal L$ and $\dot w_k=-\tau\nabla_{w_k}\mathcal L$.

For live ReLU, $\sigma(s)=[s]_+$. At a kink we use an absolutely continuous solution whose velocity lies almost everywhere in the closed convex hull of essential limiting values of the weighted negative gradient [@clarke1990, chap. 2]. A *measurable selection* assigns each seed a global solution with measurable state at each time. The two rates can use different selections, and the selection can depend on the full seed. In the globally frozen model the feature at every training and query point is $\mathbf1_{\{w_k(0)\cdot x>0\}}\,w_k(t)\cdot x$. Both $a_k$ and $w_k$ continue to train. In particular the frozen model retains changes in the magnitudes and relative positions of weights within its prescribed masks.

The observed scalar at rate $\tau$ is $Y_{\tau,m}(t)=Qf_{\theta_\tau(t)}$. Define the population-level paired slope and its signed shortfall by

$$
 s_m(t)=N^2\mathbb E\big[Y_{1/2,m}(t)-Y_{2,m}(t)\big],
 \qquad S_m(t)=c_N(t)-s_m(t).
$$

Under squared loss, the infinite-width tangent kernel generates a linear flow on the grid predictions [@jacot2018]. Here $c_N(t)$ is the same slow-minus-fast contrast, with the same factor $N^2$, for the flow generated by the initialization-averaged tangent kernel of the specified model. The factor $N^2$ is inherited from the circle experiment and is part of the units in every reported coefficient. Mirroring makes the initial grid deficit $Q_N(y-f_0)$ exactly one, so the slope equals the scaled contrast itself. A positive $S_m$ means the finite network delivers less of the two-rate difference than the kernel predicts.

The reference can be calculated from one grid eigenvalue and one circle integral at each rate. Write $k_\tau$ for the population tangent kernel, $A^*_{ij}=k_\tau(x_i,x_j)/N$ for its training operator, $\lambda_{0,N}(\tau)$ for the eigenvalue on the constant grid vector, and $k_0(\tau)=Q[k_\tau(\cdot,x_0)]$. Rotation invariance makes the last quantity the same at every node. Starting from $r^*(0)=-y$, the kernel residual is $r^*(t)=-e^{-tA^*}y$. The kernel circle mean at each rate is

$$
 b_{\tau,N}\big(1-e^{-\lambda_{0,N}(\tau)t}\big),
 \qquad b_{\tau,N}=\frac{k_0(\tau)}{\lambda_{0,N}(\tau)} .
$$

Thus $c_N(\infty)=N^2(b_{1/2,N}-b_{2,N})$ whenever the population Gram is positive definite. For either ReLU model $k_0(\tau)=(2+\tau)/\pi^2$. The two targets used below have the same grid mean and hence the same reference. The dependence of their shortfalls on the target comes from finite-network training.

## Main results

### Theorem 1. Smooth activations and globally frozen ReLU gates

Let $\sigma\in C^3(\mathbb R)$ have bounded first, second and third derivatives. Assume the initialization-averaged grid Gram is positive definite at both rates. There are $c,C>0$, independent of width and time, such that for every positive even $m$,

$$
 \sup_{0\le t\le e^{cm}} |S_m(t)|\le C/m.
$$

For all sufficiently large even $m$ there is one measurable seed event $G_m$ for both rates, with $\Pr(G_m)\ge1/2$ and $\Pr(G_m^c)\le 4N^2e^{-b m}$ for some $b>0$. On $G_m$ both parameter paths converge, their limits interpolate every training label, and the circle readouts converge. With $s_{m\mid G_m}(\infty)$ defined by conditioning the paired expectation on this event, $|c_N(\infty)-s_{m\mid G_m}(\infty)|\le C/m$.

Globally frozen ReLU satisfies both conclusions. It also satisfies the unconditional endpoint estimate $|S_m(\infty)|\le C/m$ at every positive even width. For both frozen and live ReLU, every initial state and every global Clarke flow have finite parameter length and a circle-readout limit. More precisely, at fixed $N,y,\tau$ let $B=1+m+\|\theta(0)\|_\infty$ and measure length in the norm $\|v\|_\tau^2=\sum_k(v_{a_k}^2+\|v_{w_k}\|_2^2/\tau)$. The length is at most $C B^{18}$, and the absolute terminal circle mean at most $C B^{37}$. These all-seed bounds give an integrable majorant even for initial states with very small empirical Gram eigenvalues.

The conditioning in the smooth theorem is necessary under its stated hypotheses. There exists a bounded $C^\infty$ activation with all derivatives bounded and both population Grams positive definite on the three-point grid. For $y_j=1+\cos u_j$ and each $m=6b$ with integer $b\ge8$, a measurable set of seeds gives convergence and interpolation at both rates. On this set the positive part of $N^2(Y_{1/2,m}(\infty)-Y_{2,m}(\infty))$ has infinite Gaussian integral. This example satisfies the finite-time and conditional endpoint conclusions above. [Smooth and frozen laws](../formal/HeadlineSmooth.lean#L183-L244) · [All-seed length estimates](../formal/StrataEndpoint.lean#L485-L511) · [Mathlib-only statement](../Challenge/Basic.lean#L63-L211) · [Proof](../Solution/Basic.lean#L160-L482)

### Theorem 2. Signed endpoint law for moving ReLU gates

Take either $y_j=1+\cos u_j$ (mixed) or $y_j=1$ (constant). For every fixed odd $N\ge3$ there are deterministic coefficients $\kappa_{\rm mir}^{\rm mix}(N)>0$ and $\kappa_{\rm mir}^{\rm const}(N)>0$. For the corresponding target $h$ and every sequence of measurable selections of global Clarke flows,

$$
 \lim_{L\to\infty}\sqrt{2L}\,S_{2L}(\infty)=\kappa_{\rm mir}^{h}(N).
$$

Measurable selections exist, and the contrast under the expectation is integrable. Each endpoint is the actual limit of the finite network as training time tends to infinity. Width tends to infinity after this endpoint is taken. In particular $mS_m(\infty)\to+\infty$ for either target, so an inverse-width bound cannot hold for live ReLU on any of these grids. The limits concern the signed mean over seeds. Individual samples also have a random initial Gram, and the size of an individual shortfall need not determine the bias. [Coupled endpoint laws](../formal/HeadlineReLUComplete.lean#L19-L64) · [Measurable global selections](../formal/ReLUClarkeExperiment.lean#L20-L65) · [Mathlib-only statement](../Challenge/Basic.lean#L233-L311) · [Proof](../Solution/Basic.lean#L485-L613)

To define the coefficient, consider the training face $w\cdot x_i=0$. In the hidden plane it has two tangential directions. At either direction let $g_l^0$ denote the binary gate at node $l\ne i$, set $s=-r_i^*/N$, and put $u=-N^{-1}\sum_{l\ne i}g_l^0(x_l\cdot x_i)r_l^*$. The two mirror branches start at a common rescaled normal coordinate $z$ and have velocities $\dot z_\pm=\pm(u+s g_\pm)$, with $g_\pm\in\partial[z_\pm]_+$. At the resonant three-point mixed face of the slow copy the physical continuation releases captured mass immediately when the face changes from attracting to repelling. Either outgoing side gives the same projected integral. Write $g_0=\mathbf1_{\{z>0\}}$ and

$$
 D_p(t)=\int_{\mathbb R}\big(g_+(t,z)^p+g_-(t,z)^p-2g_0\big)\,dz,
 \qquad p\in\{1,2\}.
$$

For each target its coefficient is $C_{2,N}-C_{1/2,N}$, where

$$
 C_{\tau,N}=\frac{N b_{\tau,N}\tau^2}{2\pi}\sum_i\sum_{\text{two directions}}
 \int_0^\infty\big[(s/2-u)D_1-s D_2\big]\,dt .
$$

The square of the gate enters through the diagonal hidden-weight term in the training Gram. When the two normal velocities point toward the face, a convex combination can keep a neuron on it. This is the sliding motion of a discontinuous vector field [@filippov1988]. During sliding, an admissible gate can be strictly between zero and one. Replacing $g^2$ by $g$ on that interval would change the coefficient.

### Theorem 3. Target dependence and pure sliding

For the mixed target, along odd integers tending to infinity,

$$
 \frac{\kappa_{\rm mir}^{\rm mix}(N)}{N}\longrightarrow L_{\rm mix},
 \qquad 0.53930430860<L_{\rm mix}<0.53930430862.
$$

For the constant target,

$$
 \kappa_{\rm mir}^{\rm const}(N)\longrightarrow \frac{21\pi^3}{800}
 \ \in\ (0.81391476285786,\,0.81391476285788),
 \qquad \frac{\kappa_{\rm mir}^{\rm const}(N)}{N}\longrightarrow0 .
$$

At each constant-target face, for either rate, either tangential direction and every physical scalar path family, the first moment vanishes while the second is strictly negative for almost every $t>0$. With $\lambda=\lambda_{0,N}(\tau)$ their exact values are

$$
 D_1(t)=0,\qquad D_2(t)=-\frac{1-e^{-\lambda t}}{4N\lambda}.
$$

The constant target therefore exhibits a positive paired bias even when the entire linear gate defect vanishes. In the mixed target the first harmonic changes the normal drive from one face to the next. The difference between target coefficients grows visible in the grid limit although their population-kernel predictions agree at every fixed grid. Both large-grid statements take the limit of the fixed-grid coefficients in Theorem 2. The interval for $L_{\rm mix}$ is a proved enclosure. The value 1.304715 quoted for $N=3$ is a numerical evaluation of a particular finite-grid face integral. [Coefficient limits and sliding moments](../formal/HeadlineReLU.lean#L165-L202) · [Mathlib-only statement](../Challenge/Basic.lean#L328-L420) · [Proof](../Solution/Basic.lean#L616-L832)

## The population benchmark on the circle

Consider two inputs separated by the shorter angle $d\in[0,\pi]$. A single readout derivative contributes the product of the two ReLU features to the tangent kernel. A hidden-weight derivative contributes the inner product of the inputs, multiplied by $\tau a^2$ and by the two gates. The factor $1/m$ from the gradients is canceled by the sum over the $m$ neurons. We can therefore calculate the population kernel from one Gaussian triple. Write $U=w\cdot x(0)$ and $V=w\cdot x(d)$. Since $\mathbb E a^2=1$, the required hidden-weight moment is determined by the probability that both projections are positive.

To compute the two moments, express $w$ in polar form as $R x(\phi)$. Its angle is uniform and independent of $R$, with $\mathbb E R^2=2$. The two active semicircles overlap in an arc of length $\pi-d$. For the feature product we integrate $R^2\cos\phi\cos(\phi-d)$ on that arc. For the gate product we integrate its indicator. This gives

$$
 \mathbb E[U_+V_+]=\frac{\sin d+(\pi-d)\cos d}{2\pi},
 \qquad \mathbb P(U>0,V>0)=\frac{\pi-d}{2\pi}.
$$

For unit inputs these are half the order-one and order-zero arc-cosine kernels, respectively [@cho2009]. Adding $\tau\cos d$ times the second quantity to the first yields the angular kernel $k_\tau(d)=[\sin d+(1+\tau)(\pi-d)\cos d]/(2\pi)$. A frozen and a live neuron have the same initial derivatives away from zero projections, so this computation supplies the reference for both. [Gaussian moments and angular kernel](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleKernelIdentification.lean#L84)

Extend the kernel evenly around the circle and denote its complex Fourier coefficients by $\widehat k_\tau(n)$. Integration gives $\widehat k_\tau(0)=(2+\tau)/\pi^2$ and $\widehat k_\tau(1)=(1+\tau)/8$. At the grid nodes, harmonics whose frequencies differ by a multiple of $N$ take identical values. Consequently the sampled eigenvalue of mode $j$ is $\lambda_{j,N}(\tau)=\sum_{n\equiv j\pmod N}\widehat k_\tau(n)$. In particular, the denominator of $b_{\tau,N}$ includes every frequency in the zero residue class, while angular integration leaves just $\widehat k_\tau(0)$ in the numerator. Their combined weight in that residue class, relative to the zero coefficient, increases with the hidden rate, giving $b_{1/2,N}>b_{2,N}$. [Sampled spectrum](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleGridSpectrum.lean#L241) · [Strict rate ordering](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleFiniteCoefficient.lean#L184)

For example, on the three-point grid each row has one diagonal and two equal off-diagonal kernel values. If these values are $D$ and $E$, the constant vector has eigenvalue $(D+2E)/3$ and the first cosine has eigenvalue $(D-E)/3$. For the target $1+\beta\cos u$, the residual at node $i$ is therefore $-e^{-\lambda_{0,3}t}-\beta\cos u_i\,e^{-\lambda_{1,3}t}$ in the population flow. The cosine changes the residual that drives a neuron at a particular training face. Its contribution to the kernel circle mean sums to zero across the three nodes. [Three-node eigenvalues](../formal/N3RateData.lean#L12-L13) · [Population residual](../formal/ReLUTargetModes.lean#L87-L95)

The resulting endpoint means on this grid are approximately $0.979688$ at the slow rate and $0.953114$ at the fast rate, for either target. Multiplying their difference by nine gives a common benchmark $c_3(\infty)\approx0.239159$. Thus even the infinite-width predictor has a nonzero slow-minus-fast contrast. Subtracting the finite-network contrast from this value removes that zeroth-order rate effect and allows the response to moving gates to be measured on its own width scale. [Exact benchmark formula](../formal/HeadlineReLU.lean#L61-L68) · [Numerical values](../experiments/kernel-reference.csv)

## Significance in machine learning theory and relation to prior work

A central question in deep learning theory is how finite-width networks depart from their infinite-width kernel linearization [@jacot2018; @chizat2019] and whether smooth perturbative expansions capture the behavior of practical piecewise-linear architectures. For sufficiently smooth activations, the neural tangent hierarchy bounds the rate of change of the empirical tangent kernel by $O(1/m)$ up to logarithmic factors on finite windows [@huang2020, Corollary 2.4]. Diagrammatic expansions [@dyer2020] and effective field theories of wide networks [@roberts2022] likewise organize finite-width corrections as analytic power series in $1/m$. For polynomial activations, correlation functions of network derivatives follow explicit inverse-width scaling laws, while numerical experiments in the same study observe different width exponents for piecewise-linear activations [@aitken2020, Theorem 1 and Table 1]. Theorems 1–3 turn this smooth-versus-ReLU discrepancy into a sharp, unconditional mathematical separation on a single signed training observable:

1. **Failure of smooth $1/m$ asymptotics for ReLU even under antisymmetrical initialization.** Mirrored (antisymmetrical) initialization [@zhang2020] removes the $O(1)$ initial-output fluctuation and cancels first-order kernel drift in smooth networks, yielding the $O(1/m)$ law of Theorem 1 over exponentially long horizons and on high-probability interpolating endpoints. Theorem 2 proves that for live ReLU networks under the exact same initialization, parameterization, and loss, $m S_m(\infty)\to+\infty$ on every odd grid $N\ge 3$. Perturbative $1/m$ expansions are therefore not merely harder to justify for ReLU—they fail at the leading width exponent.
2. **Causal isolation of activation-boundary crossings and Filippov sliding.** Both the globally frozen ReLU model (Theorem 1) and the live ReLU model (Theorem 2) update both readout and hidden weights, start from identical mirrored Gaussian weights, and share the same empirical tangent kernel almost surely at initialization. Yet globally frozen ReLU obeys the unconditional $O(1/m)$ endpoint law, whereas live ReLU exhibits a $\Theta(m^{-1/2})$ bias. This isolates the anomalous scaling specifically to *neurons crossing or sliding along activation hyperplanes* rather than generic finite-width weight displacement. Moreover, Theorem 3's constant-target analysis proves that on attracting faces the linear gate defect vanishes identically ($D_1(t)=0$ a.e.), while the strictly negative quadratic defect $D_2(t)<0$ survives exclusively because fractional Clarke/Filippov sliding gates satisfy $g^2<g$ on $(0,1)$ [@clarke1990; @filippov1988]. Nonsmooth sliding—often dismissed as a measure-zero artifact in smooth heuristics—thus drives a leading-order, strictly positive macroscopic bias.
3. **Target-dependent scaling and breakdown of kernel-level invariance.** In the infinite-width kernel limit, rotational symmetry makes the circle readout depend on the training labels solely through their grid mean $Q_N y=1$, so the constant target $y_j=1$ and the mixed target $y_j=1+\cos u_j$ share the exact same population benchmark $c_N(\infty)$ on every grid. Theorem 3 proves that moving ReLU gates break this kernel-level invariance at leading finite-width order: as grid size $N$ grows, the mixed-target bias scales as $\Theta(N/\sqrt m)$ with certified limit $L_{\rm mix}\in(0.53930430860,0.53930430862)$, whereas the constant-target bias remains $\Theta(1/\sqrt m)$ with limit $21\pi^3/800$. Even inside NTK parameterization—before entering feature-learning ($\mu$P) scalings where internal representations move at order one [@yang2021]—ReLU gate motion introduces target-geometry-dependent inductive bias that persists at arbitrarily large width.
4. **Sharpness of infinite-time conditioning versus ReLU global homogeneity.** Theorem 1 also exposes a structural distinction in infinite-time generalization theory. Even for a bounded $C^\infty$ activation with uniformly bounded derivatives of all orders, strictly positive-definite population Grams, and exponentially rare bad initializations $\Pr(G_m^c)\le 4N^2e^{-bm}$, rare convergent interpolating seeds can force the unconditional infinite-time contrast to have infinite expectation. By contrast, the global homogeneity of ReLU yields universal polynomial all-seed length bounds ($CB^{18}$ in parameter length and $CB^{37}$ in terminal circle readout), guaranteeing unconditional integrability of the infinite-time endpoint across every measurable Clarke selection.

The formal theorems use mirrored Gaussian initialization. The numerical experiments in the next section also compare independent Gaussian neurons, smooth and continuously differentiable activations, and leaky ReLU. Those comparisons measure how far the observed separation extends across models and initialization laws, while the largest mirrored-network experiment (up to $2^{31}$ neurons) tests the quantitative accuracy of the face-integral coefficient alongside its sampling and integration uncertainties.

All mathematical theorems and intermediate bounds are machine-checked in Lean 4 and Mathlib [@demoura2021; @mathlib2020], eliminating unverified asymptotic heuristics across the mirrored parity cancellations, Filippov sliding moments, small-ball anticoncentration for the resonant three-node release, and finite-grid sign certificates. The [statement audit](statement-audit.md) gives the Lean declaration and exact source line range for every theorem, together with the Mathlib-only comparator specification and axiom audit.
