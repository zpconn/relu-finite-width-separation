# Actual critical-width contrast on growing training horizons

Take odd $N\to\infty$, even widths $m/N^2\to c\in(0,\infty)$, mirrored standard Gaussian initialization, and the grid target $y_i=1+\cos\theta_i$. Use the same initial neurons for the two actual ReLU flows with $\tau=1/2,2$. Write $X_T=N^2(Q-Q_N)f_T$ for a single copy's circle alias. The following theorem takes one joint width, grid and training-time limit.

**Theorem.** For every deterministic $T_N\to\infty$ with $T_N\le N^{1/20}$, the signed expectation of the actual paired alias satisfies

$$
c_N-\mathbb E\big[X_{1/2,T_N}-X_{2,T_N}\big]\ \longrightarrow\ P(c)>0 .
$$

If also $T_N\ge C\log(2N)$ for a sufficiently large fixed $C$, then separately for each rate $N^2\mathbb E|Q_N(f_{T_N}-y)|\to0$. Consequently the full signed slope satisfies

$$
c_N-N^2\,\mathbb E\big[Q f_{1/2,T_N}-Q f_{2,T_N}\big]\ \longrightarrow\ P(c).
$$

This gives nonrecovery at every fixed positive ratio for the actual networks on these explicit training schedules. In particular, on these schedules and width sequences with $\liminf m/N^2>0$, recovery forces $m/N^2\to\infty$: otherwise a bounded subsequence has a further subsequence converging to a positive finite ratio, where $P(c)>0$. The grid RMS residual tends to zero faster than $1/N$ in $L^2$ at such times. The predecessor horizon is of order $N^2\log N$. Reaching that horizon or a literal interpolation endpoint changes the order of limits. The proof also keeps $c$ strictly positive. [Critical profile](threshold-necessity.md) · [Fixed-time coupling](critical-feedback.md)

## Uniform residual budget

Set $\epsilon=m^{-1/2}\asymp N^{-1}$, $H=N^{1/20}$, $D=y-f|_{\mathrm{grid}}$ and $D^*=e^{-tA}y$, with $A=A^*$ the population training Gram in the grid RMS norm. The reference contains only the constant and first cosine modes, with decay rates bounded below by a fixed $\lambda_*>0$. Write $e=D-D^*$, $W=|a|+|w|$ for an initial pair, $R=|w|$ and $\phi=\arg w$. All constants can depend on the fixed ratio and rates.

For every fixed $p\ge2$,

$$
\left\|\sup_{t\le H}\|A_t-A\|\right\|_{L^p}
+\left\|\sup_{t\le H}\|e(t)\|_N\right\|_{L^p}
\le C_p\epsilon .
\tag{1}
$$

To prove this, stop when $\int_0^t\|D\|_N$ reaches a fixed $B>2+\int_0^\infty\|D^*\|_N$. Before the stop each displacement is at most $C_B\epsilon W$ and every possible change of gate $i$ is confined to $E_i=\{|w\cdot x_i|\le C_B\epsilon W\}$. Each unnormalized Gram-entry change is bounded by the empirical mean of $C_B W^2(\epsilon+\mathbf1_{E_i}+\mathbf1_{E_j})$. Its $L^p$ norm is at most $C_p\epsilon$: in an integer moment expansion a repeated-label group costs at most $C_p\epsilon$ by conditional Gaussian integration, and a term with $d$ distinct independent labels costs at most $C_p m^{d-p}\epsilon^d$. The initial Gram error in each entry has the same $L^p$ bound. Minkowski applied to the normalized Frobenius norm yields the same operator bound uniformly up to the stop. Duhamel with the contractive actual propagator and the bounded integral of $D^*$ gives the stopped bound for $e$.

Fix $\alpha=1/16$ and $M=N^\alpha$. Outside a set of probability $O_D(N^{-D})$ for any prescribed $D$, the stopped residual error is at most $\epsilon M$ by its moments. Since $H\epsilon M=o(1)$, the budget cannot be exhausted there. On all seeds loss dissipation gives $\|D\|_N\le\|y\|_N$, and up to $H$ every neuron norm is at most $W e^{C\epsilon H}\le2W$ for large $N$. These crude all-seed bounds and Hölder complete (1). In what follows the good event includes the budget and $\sup\|e\|_N\le\epsilon M$. Its complement can be discarded in polynomially bounded quantities.

## The moving Gram after mirror cancellation

Uniformly over deterministic $t\le H$,
$$
\|A_t-A_0\|_{L^2(\mathrm{op})}=o(\epsilon).
\tag{2}
$$
Here the initial empirical operator retains its order-$\epsilon$ random disorder. To prove (2), first keep the marks $R\ge M^{-1},\,W\le M$. On the good event both trajectories have $R(t)\ge R/2$ and angular motion $O(\epsilon M^2)$. Their first-order Cartesian displacements have equal readout increments and opposite hidden increments. More precisely they are the integrals of the common reference deficit against the **circle** field evaluated at the initial parameters, times $\epsilon$, up to $C\epsilon^2(1+H)M^4$ in each coordinate. Their angles obey

$$
\phi_\pm(t)=\phi\pm\epsilon q(t)\sin\phi+O\big(\epsilon^2(1+H)M^4\big),\qquad
q(t)=-\frac{\tau a}{4R}\int_0^t e^{-\lambda_{1,N}s}\,ds .
\tag{3}
$$

Indeed the prescribed grid vector field equals its circle field up to $C(e^{-\lambda_{0,N}s}+e^{-\lambda_{1,N}s})/N$ uniformly, including both one-sided limits on a ray. Its circle vector is $e^{-\lambda_{0,N}s}e_\phi/\pi+e^{-\lambda_{1,N}s}(1,0)/4$. During the motion the change of $a/R$ is at most $C\epsilon M^4$, that of the unit direction at most $C\epsilon M^2$, and the integrated additional deficit is at most $H\epsilon M$. Substitution in the readout, hidden and angular equations gives the stated errors. The same bounds hold for a trajectory driven only by $D^*$.

The pure two-gate product at grid nodes $i,j$ is a bounded function $g_i(\phi)g_j(\phi)$ of angle. Conditional on $a,R$, push forward uniform angle by each of $F_\pm(\phi)=\phi\pm h\sin\phi$ with $h=\epsilon q(t)$. For $|h|\le1/2$ the inverse-Jacobian densities relative to uniform are $1\mp h\cos\theta+O(h^2)$ uniformly in the image angle $\theta$. This follows from $|F_\pm^{-1}(\theta)-\theta|\le|h|$ and expansion of $1/(1\pm h\cos F_\pm^{-1}(\theta))$. Thus the mean change in the **sum** of the two gate products weighted by the initial $a^2$ is $O(\epsilon^2M^6)$ on the retained marks, for arbitrary node separation. The fluctuation of the empirical mean is $O(\epsilon^{3/2})$ in $L^2$, since a nonzero term requires an initial angle within $C\epsilon |a|/R$ of one of the four relevant rays. The fourth readout moment times this fraction has expectation $O(\epsilon)$, using $\mathbb E(1/R)<\infty$, and there are $m/2$ independent initial pairs.

Replacing these ideal gates by actual gates, including fractional values at contacts, costs strips of angular width $C\epsilon^2(1+H)M^4$ around the ideal images of the ray thresholds. The conditional ideal image density is bounded by two. The $a^2$-weighted empirical strip count consequently has $L^2$ norm $O(\epsilon^2(1+H)M^8)$, by its mean and independent-pair variance. The global good event is used only for the deterministic domination of the error by strip counts. All strip means and variances are taken for independent initial marks before restricting to that event.

For the readout Gram term $h_i h_j$, use the initial masks to expand the two factors to first order. The opposite leading hidden displacements cancel. Any changed mask costs an additional $C\epsilon W^2(\mathbf1_{E_i}+\mathbf1_{E_j})$, with $L^2$ norm $O(\epsilon^2)$ after averaging. In the hidden Gram term expand the change in $a_\pm^2$ about the initial mask product. Its linear terms cancel by the equal leading readout displacements about opposite initial readouts. Again a changed mask costs $C\epsilon W^2(\mathbf1_{E_i}+\mathbf1_{E_j})$. The smooth remainders in both products are bounded by $C\epsilon^2(1+H)M^8$.

For the excluded marks use the original envelope $C W^2(\epsilon+\mathbf1_{E_i}+\mathbf1_{E_j})$. The $W>M$ part has Gaussian tail. On $R<M^{-1}$, the expectation of $W^k\mathbf1_{E_i}$ is at most $C_k\epsilon/M$ for every fixed $k$: integrate the Rayleigh density times $\min(1,C\epsilon W/R)$ from zero to $1/M$. Its empirical weighted $L^2$ norm costs at most $C(\epsilon/M+\epsilon^{3/2})$. All bounds are uniform in $i,j,t$. Normalized Frobenius domination therefore gives a right-hand side in (2) at most
$$
C[\epsilon/M+\epsilon^{3/2}+\epsilon^2(1+H)M^8]+O(N^{-10}).
$$

## Spectral filtering and the terminal grid mean

Fix either low target mode $z_i=1$ or $z_i=\cos\theta_i$. The vector $A_j z$ from one initial kernel atom is the sampling at the nodes of an angular function
$$
u(\theta)=h_\theta\, Q_N[h_i z_i]
   +\tau a^2g_\theta\,x_\theta\cdot Q_N[g_i x_i z_i] .
$$
It has circle total variation at most $C W^2$ and is a sum of a first harmonic and a $\pi$-periodic bounded-variation function. Indeed $h_\theta-h_{\theta+\pi}=w\cdot x_\theta$, and $g_\theta x_\theta-g_{\theta+\pi}x_{\theta+\pi}=x_\theta$ off the two rays. Gaussian initialization avoids all initial grid contacts almost surely. At the rays choose the half gate for this variation argument.

Use DFT indices $|k|\le(N-1)/2$ and $1/N$ normalization. First differences on the cyclic grid give $|\widehat u_k|\le C W^2/(1+|k|)$ for every $k$. For odd $|k|\ge3$ there is the stronger bound $|\widehat u_k|\le C W^2/N$. The first harmonic is orthogonal to these modes. In the $\pi$-periodic component the grid shift by $(N+1)/2$ places the argument at $\theta_i+\pi/N$ modulo $\pi$. The intervals $[\theta_i,\theta_i+\pi/N]$ are disjoint on the full circle. The average absolute change is therefore at most the total variation divided by $N$. In the shifted DFT the multiplier difference has modulus $|1+e^{ik\pi/N}|\ge1$ for odd $k$ in range. Independence and centering then bound the variance of each coefficient of $(A_0-A)z$ by $C\epsilon^2/(1+k^2)$, or $C\epsilon^2/N^2$ for odd $|k|\ge3$.

At even modes the population discrete eigenvalue satisfies $\lambda_{k,N}\ge c'/(1+k^2)$. To check this lower bound, on the continuum use the hidden feature $g_\phi(\theta)x_\theta$. Its two-coordinate Fourier coefficient at $k$ has squared length equal to half the sum of the squared mask coefficients at $k-1,k+1$, using $x_\theta=(\cos\theta,\sin\theta)$. All odd mask coefficients have magnitude $1/(\pi |n|)$. The expected hidden feature power at even $k$ is therefore bounded below by $c'/(1+k^2)$, including the rate and the readout second moment. Rotating the atom makes distinct continuum modes orthogonal in the population kernel. Grid eigenvalues sum its nonnegative alias powers. The first harmonic also has a fixed positive eigenvalue.

Variation of constants with the population operator gives
$$
e(t)=-\int_0^t e^{-(t-s)A}(A_0-A)D^*(s)\,ds+\mathcal R(t).
$$
The two remaining sources are $(A_s-A_0)D^*(s)$ and $(A_s-A)e(s)$. The first costs $o(\epsilon)$ in $L^2$ by (2) and the bounded reference integral. The second costs $O(H\epsilon^2)$ by (1) with $p=4$. These bounds are uniform over deterministic $t\le H$.

For the displayed convolution, split at $s=t/2$. Before that time apply Parseval and the per-mode variance bounds. The contribution of even modes uses
$$
\sum_{k\ge0}\frac{\exp[-c't/(1+k^2)]}{1+k^2}\le C(1+t)^{-1/2}.
$$
This follows by splitting into dyadic intervals about $\sqrt{1+t}$. The higher odd modes contribute $O(1/N)$ to the variance in units of $\epsilon^2$, even without damping. After $t/2$ the reference input has exponentially small time integral, and $\|(A_0-A)z\|_{L^2}\le C\epsilon$. Thus
$$
\|D(t)\|_{L^2(\mathrm{RMS})}\le C e^{-\lambda_* t}
 +C\epsilon[(1+t)^{-1/4}+N^{-1/2}]+o(\epsilon)
 \qquad(0\le t\le H).
\tag{4}
$$

The grid mean satisfies $(Q_N D)'=-\lambda_{0,N}Q_N D-Q_N[(A_t-A)D]$. At $T=T_N\ge C\log(2N)$ take $C>6/\lambda_*$. The initial value and the convolution up to $T/2$ are exponentially damped by at least $e^{-\lambda_*T/2}=o(\epsilon^2)$. On $T/2\le s\le T$, (4) gives $\|D(s)\|_{L^2}=o(\epsilon)$ uniformly, and (1) gives $\|A_s-A\|_{L^2}\le C\epsilon$. Cauchy–Schwarz bounds the mean absolute forcing by $o(\epsilon^2)$. The remaining exponential convolution has bounded integral. This proves $N^2\mathbb E|Q_ND(T)|\to0$ with the correlated empirical operator and residual.

## Quantitative control of the signed alias

Couple the actual and prescribed trajectories using identical initial pairs, writing $p_a,p_p$ for their polar coordinates and $\phi_a,\phi_p$ for their angles. The exact single-neuron contribution to $X_T$, before the empirical average divided by $\epsilon$, is $aR B_N(N\phi)$ with the folded periodic extension of $B_N$. Its derivative converges uniformly on each open cell to the folded sawtooth $B'(u)=u/\pi$, with error $O(N^{-2})$ there. The jump is only in the derivative. The explicit functions and vector field are given in the critical-profile calculation. [Folded alias and grid field](threshold-necessity.md)

For the retained marks and good event of (3), put $\phi_0(s)=\phi+\epsilon q(s)\sin\phi$ for one branch with its signed initial readout. Both fast phases are within
$$
\Delta=C N\epsilon^2(1+H)M^4
$$
of $N\phi_0(s)$. Conditional on $a,R$ on this cutoff, the fast phase $N\phi+N\epsilon q(s)\sin\phi$ modulo $2\pi$ has density bounded by an absolute constant. Its derivative is between $N/2$ and $2N$ and its degree is $N$. Thus the expected initial-pair fraction within $2\Delta$ of any of the finite folded cell or arc-sign jumps is at most $C\Delta$, at each time including $T$. These unconditional counts also dominate contacts on the good event.

Subtract the two angular equations and multiply their difference by $N/\epsilon$. The resulting leading difference is
$$
\frac{N}{\epsilon}(\phi_a(T)-\phi_p(T))
=N\tau\frac{a}{R}\int_0^T Q_N[e_i(s)g_i^0\sin(\theta_i-\phi)]\,ds
+\mathrm{error}.
\tag{5}
$$
The estimates below bound the error after multiplication by the terminal initial amplitude $aR$ in expected empirical absolute mean. For the smooth circle field on the retained marks its polar angular component $(a/R)V\cdot t_\phi$ is Lipschitz with coefficient $C M^3(e^{-\lambda_{0,N}s}+e^{-\lambda_{1,N}s})$. Equation (3) and the corresponding radial and readout estimates put the actual and prescribed coordinates within $C\epsilon^2(1+H)M^4$ of each other. This part of the scaled error costs at most $C N\epsilon^2(1+H)M^9$. The first grid correction, after the factor $N$, is a bounded sawtooth and arc sign times smooth factors of size $O(M^2)$ and the same time envelope. Away from jumps their differences cost $O(M^4\Delta)$, allowing the amplitude weight. At jumps use $O(M^4)$ and the $C\Delta$ fraction above. The uniform second grid correction costs $O(M^4/N)$. Changes in the smooth prefactors add at most $C\epsilon(1+H)M^9$.

In the force from $e$, replacement of the continuous factors by their initial values costs at most $C N\epsilon^2 H M^7$ after the amplitude weight, using $\|e\|_N\le\epsilon M$. The moving masks differ from the initial masks at at most $C(1+N\epsilon M^2)$ nodes because of the angular travel bound. By Cauchy–Schwarz their replacement costs at most $C N\epsilon H M^5 \sqrt{(1+N\epsilon M^2)/N}$. All these errors vanish with $H=N^{1/20}$ and $M=N^{1/16}$. In particular $HM^6/\sqrt N=o(1)$, $H^2M^{10}/N=o(1)$ and $H/M=o(1)$. These three budgets also suffice for the terminal replacements and cutoff removal below. They use no independence between the residual and the actual angular paths.

In the alias difference the amplitudes $aR$ of the two paths differ by $O(\epsilon^2(1+H)M^5)$. In the term containing the phase difference, replacing the endpoint amplitude by its initial value costs $O(\epsilon (1+H) M^6)$ since $(N/\epsilon)|\phi_a-\phi_p|\le C(1+H)M^4$ on this cutoff. Replacing the difference quotient of $B_N$ by $B'(\operatorname{wrap}_\pi(N\phi_0(T)))$ costs, in expected empirical mean, at most $C(1+H)M^6(\Delta+N^{-2})$. Use the uniform derivative bound outside the endpoint jump strips, and the Lipschitz bound and their expected fraction inside. In particular this replacement remains valid for sample-dependent jumps of the actual paths.

After these replacements (5) contributes
$$
N\tau\int_0^T Q_N[e_i(s) F_i]\,ds,\qquad
F_i=\frac1m\sum_j \mathbf1_{\{R_j\ge M^{-1},W_j\le M\}}
 a_j^2 B'(\operatorname{wrap}_\pi(N\phi_{0,j}(T)))
 g_{ij}^0\sin(\theta_i-\phi_j).
$$
The centered empirical row has expected squared RMS norm $O(1/m)$ by independent pairs and the Gaussian fourth moment. Its mean is uniformly $O(1/N)$. To see the rate, condition on $a,R$. On each smooth arc of the initial half-circle mask integrate the periodic zero-mean sawtooth against the weight $g_i^0\sin(\theta_i-\phi)$ in $\phi$. Its phase is $\Phi=N\phi+N\epsilon q(T)\sin\phi$, with $\Phi'\ge N/2$ and $|\Phi''|\le N/2$. A bounded periodic primitive of the sawtooth and integration by parts give $C/N$ from the finitely many edges, the derivative of the weight, and $\int|\Phi''|/|\Phi'|^2$. Now average $a^2$. Thus $\|F\|_{L^2(\mathrm{RMS})}=O(1/N)$ and (1) bounds the expected absolute contribution by $C H\epsilon=o(1)$. The good-event restriction only decreases the upper bound obtained by taking the absolute product.

It remains to remove the mark cutoff in the alias itself. On the good event the actual and prescribed trajectories have displacement at most $C\epsilon W$. For each subtract their common initial amplitude and leading phase, $aR B_N(N\phi_0(T))$, before division by $\epsilon$. As in the fixed-time estimate, on $R>2C\epsilon W$ the resulting absolute envelope is
$$
C\big[W^2+|a|W^2/R+H K_N W^2\big],\qquad
K_N=\epsilon^{-1}\sup_{t\le H}\|e(t)\|_N .
$$
Indeed the smooth prescribed part of the angular increment minus $\epsilon q(T)\sin\phi$ is bounded by $C(\epsilon^2 W^2/R^2+\epsilon(|a|+\epsilon W)/(NR))$ using the bounded displacement and the integrable reference input. Its extra residual force costs $C\epsilon^2 H K_N (|a|+\epsilon W)/R$. Multiplication by $N|a|R/\epsilon$ gives the stated envelope. On $R\le2C\epsilon W$ the scaled amplitude is at most $CW^2$, with restricted expectation $O(\epsilon^2)$. The tail integral of $|a|W^2/R$ on $R<M^{-1}$ is $O(M^{-1})$. In the term with $K_N$, (1) and Cauchy–Schwarz against the empirical average of $W^2$ on the removed marks give $O(H/M)$ or smaller by the Gaussian radial law. The $W>M$ tail is smaller than every inverse power. On the global exceptional event the crude bound for the scaled alias of either network is $C\epsilon^{-1}m^{-1}\sum W_j^2$ since $\epsilon H=o(1)$. Its contribution vanishes by the available moments and failure probability.

We have proved $\mathbb E|X_T-X_T^{\mathrm{prescribed}}|\to0$ uniformly over deterministic $T\le H$. For the prescribed flow, the proof of the signed profile extends to every $T_N\to\infty$ by running its time integrals with the factors $\mathbf1_{s\le T_N}$. The two deterministic low modes have an integrable exponential envelope, the translated leading angle $q(T_N)$ converges on each fixed mark, and the cutoff-removal majorant is independent of $T_N$. This gives $P(c)$ for the paired alias. Combining with the grid-mean estimate proves the full-slope assertion.

## What the frozen resolvent controls through infinite time

Consider the matched **linear tangent predictor fixed at initialization**, with grid residual deficit $D_0(t)=e^{-tA_0}y$ and circle prediction $Y_0(t)$. Let $G$ be the sector concentration event on which $\|A^{-1/2}(A_0-A)A^{-1/2}\|\le\rho=O(\sqrt{N\log(em)/m}+N\log(em)/m)$. At the present ratios $\rho\log N=o(1)$ and the failure probability is arbitrarily small in powers of $m$. There is uniform control of its entire later interpolation correction in **scaled absolute mean**:
$$
\sup_{T\ge C\log(2N)} N^2\mathbb E\big[\mathbf1_G|Y_0(\infty)-Y_0(T)|\big]\ \longrightarrow 0.
\tag{6}
$$
The supremum is over deterministic times outside the expectation. The inverse below is used only on $G$.

Let $p=b_{\tau,N}Q_N$, $e_0=q_0-pA_0$ and $z=A^{-1}y$. The frozen tail equals
$$
p e^{-TA_0}y+e_0 e^{-TA_0}z-e_0 A_0^{-1}e^{-TA_0}(A_0-A)z .
$$
First run the spectral argument above for $D_0$, for which the moving-Gram term is zero, at $H_0=C\log(2N)$. It gives $\|D_0(H_0)\|_{L^2}=o(\epsilon)$ and $\mathbb E|Q_ND_0(H_0)|=o(\epsilon^2)$. Contraction preserves the first bound at every later time. The constant-mode equation with the fixed perturbation $A_0-A$ and its $O(\epsilon)$ second-moment norm then preserves the second bound uniformly. This controls the first displayed term. The centered empirical row has $\|e_0\|_{L^2}\le C\epsilon/N$ by the initial quadrature estimate. The same contraction and Duhamel estimate for $z$, another bounded combination of the two low modes, gives $\|e^{-TA_0}z\|_{L^2}=o(1)$ uniformly after $H_0$. Thus the second term is also $o(N^{-2})$ in absolute mean.

For the last term put $\bar u=A^{-1/2}e_0^*$ and $\bar v=A^{-1/2}(A_0-A)z$. The initial resolvent calculation gives $\mathbb E\|\bar u\|\|\bar v\|=O(1/m)$. The intervening filter $A^{1/2}A_0^{-1}e^{-TA_0}A^{1/2}$ differs in operator norm from $e^{-TA}$ by $O(\rho\log(2N))$, uniformly in $T\ge0$. To verify this, factor off $A^{1/2}A_0^{-1}A^{1/2}=I+O(\rho)$. Relative Gram comparability gives $\|A^{-1/2}e^{-sA_0}A^{1/2}\|\le C$ by factoring through $A_0^{1/2}$ and its inverse. Duhamel for this conjugated semigroup against $e^{-sA}$ costs at most $C\rho\int_0^\infty\|A e^{-sA}\|ds=O(\rho\log(2N))$ since the spectral condition number is $O(N^2)$. At critical width the cost after the $N^2$ scaling vanishes.

For the deterministic contraction $W_T=e^{-TA}$ the same-label and distinct-label estimates of the initial resolvent proof still hold uniformly. In the diagonal contribution the within-sector odd angular offset multiplies a matrix independent of that offset. The matrix there is now $U_s A^{-1/2}W_T A^{-1/2}U_s^*$, with norm at most $C N$. Thus the single-label signed expectation is $O(1/N)$ by the same angular reflection. Its second moment stays bounded. For distinct labels the directional covariance of $v_j$ remains bounded when tested against $W_T u_k$; its unconditional second moment is $O(1/N)$. With $L=m/2$ independent labels this gives
$$
\mathbb E|\langle\bar u,W_T\bar v\rangle|
 \le C[(LN)^{-1}+L^{-3/2}+(L\sqrt N)^{-1}]=o(N^{-2}).
$$
This proves (6). [Within-sector reflection, atom covariances and initial frozen CLT](critical-static-resolvent.md)

For actual interpolation the additional term is the signed change in the moving network after the proved horizon. At $H=N^{1/20}$, (2) and (4) even give $\|D(H)\|_{L^2}\le C\epsilon N^{-1/80}$. Assuming a persistent gap of order $N^{-2}$ beyond $H$ would bound the remaining parameter length by $C N\|D(H)\|_N$. The scaled alias gradient has norm of order at most $N$ at the usual parameter scale, so this length bound still allows an alias change of order $N^{79/80}$. Estimate (6) uses centering of independent initial marks against a deterministic spectral filter. The empirical sector offsets and filter after time $H$ depend on the same residual. The frozen theorem therefore isolates a later training contribution for which a corresponding signed estimate is still needed. [Actual late-time measurements and exact splitting](critical-tail-audit.md)

There is also a separate integrability issue at critical width. For $m\asymp N^2$ a specified sector receives no independent initial pair with probability $(1-1/(2N))^{m/2}=e^{-\Theta(N)}$. Hence any event requiring every sector represented already excludes at least this much probability. The available all-path second moment is bounded above by $\exp[C N^2\log(2N)+C\log(2m)]$. Combining just these rates by Cauchy–Schwarz gives no vanishing contribution. A typical-seed signed terminal estimate would still require a sharper exceptional-seed argument to imply an unconditional endpoint theorem. [All-path endpoint bound](endpoint_growth.md)
