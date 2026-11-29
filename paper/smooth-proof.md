# Proof of Theorem 1: Smooth and frozen inverse-width laws

Throughout this section fix an odd integer $N\ge3$, labels $y\in\mathbb R^N$ with $Q_Ny=1$, and width $m=2L$. For either a bounded-$C^3$ smooth activation $\sigma$ with positive-definite population Gram $A^*$ at $\tau\in\{1/2,2\}$ or globally frozen ReLU, write $\langle u,v\rangle_N=N^{-1}\sum_{i=0}^{N-1}u_iv_i$, $\|v\|_N^2=\langle v,v\rangle_N$, $K_t(x,x')$ for the empirical tangent kernel weighted by $\tau$ on hidden coordinates, and
$$
(A_t v)_i=\frac1N\sum_{j=0}^{N-1} K_t(x_i,x_j)v_j,
\qquad q_t v=\frac1N\sum_{j=0}^{N-1} Q_x K_t(x,x_j)v_j.
$$

::: {#lem-coercivity .lemma title="Readout ODE, bounded-neuron coercivity event, and interpolation"}
For every mirrored draw and either model (smooth or globally frozen ReLU), the grid residual $r(t)=f_{\theta(t)}|_{\rm grid}-y$ and circle readout $Y(t)=Qf_{\theta(t)}$ satisfy
$$
\dot r(t)=-A_t r(t),\qquad \dot Y(t)=-q_t r(t),\qquad r(0)=-y,\qquad Y(0)=0.
$$
Moreover, let $\lambda>0$ be strictly below the least eigenvalue of $A^*$ at both rates $\tau\in\{1/2,2\}$, and set $k=\lambda/4$. There exists $b>0$ such that for all sufficiently large even $m=2L$, there is a common measurable seed event $G_m$ satisfying $\Pr(G_m^c)\le 4N^2e^{-bm}$ and $\Pr(G_m)\ge1/2$ on which, at both rates $\tau\in\{1/2,2\}$ and all $t\ge0$:

1. $\langle v, A_t v\rangle_N\ge k\|v\|_N^2$ for all $v\in\mathbb R^N$;
2. $\|r(t)\|_N\le e^{-kt}\|y\|_N$;
3. every neuron parameter converges as $t\to\infty$, the limit interpolates all labels ($r(\infty)=0$), and $Y(t)$ converges to a finite limit $Y(\infty)$. [Integrated readout equations](../formal/SmoothReadout.lean#L163-L191) · [Bounded-neuron concentration](../formal/SmoothCoercivity.lean#L289-L362) · [Continuation and interpolation](../formal/SmoothInterpolation.lean#L142-L154)
:::

::: {.proof}
Differentiating $f_{\theta(t)}(x)$ along the gradient flow yields $\dot r=-A_t r$ and $\dot Y=-q_t r$; in the globally frozen model the initial indicator $\mathbf 1_{\{w_k(0)\cdot x>0\}}$ is constant in $t$, so differentiating under the circle integral applies across the finite measurable hemisphere partition.

For frozen ReLU, strict positivity of $A^*$ follows from Proposition 3.1. Truncate the pair sum in $A_0$ to pairs with initial norm below a fixed cutoff $R$; omitted pairs contribute a positive semidefinite matrix, and the expected retained Gram tends entrywise to $A^*$ as $R\to\infty$, so a fixed $R$ preserves a positive gap at both rates. Because the retained entries are bounded independent averages over $L=m/2$ pairs, sub-Gaussian concentration and a union bound over both rates and $N^2$ entries produce $G_m$ with $\Pr(G_m^c)\le 4N^2e^{-bm}$ on which the retained initial Gram has gap at least $\lambda/2$.

By continuity, while every retained neuron remains inside a fixed neighborhood of its initialization, the retained (and hence full) Gram $A_t$ maintains gap $\ge k=\lambda/4$. This implies $\frac{d}{dt}\|r\|_N^2=-2\langle r,A_t r\rangle_N\le -2k\|r\|_N^2$, hence $\|r(t)\|_N\le e^{-kt}\|y\|_N$ and $\int_0^t\|r(s)\|_N\,ds\le\|y\|_N/k$. Since each retained neuron has speed at most $C m^{-1/2}\|r(t)\|_N$, its total displacement is strictly smaller than the neighborhood radius for large $m$, closing the bootstrap for all $t\ge0$. Every non-retained neuron likewise satisfies an integrable speed bound weighted by its own initial norm, so every parameter converges and continuity gives $r(\infty)=0$ and convergence of $Y(t)$.
:::

::: {#lem-mirror-motion .lemma title="Mirrored first-variation cancellation and inverse-width kernel comparison"}
Let $M_d=L^{-1}\sum_{j=1}^L(1+\|p_j(0)\|_\infty)^d$ for the $L$ independent initial triples $p_j(0)=(a_j,w_j)$, and define the static predictors
$$
\Phi_t(A,q)=q\int_0^t e^{-sA}y\,ds,\qquad \Phi_\infty(A,q)=qA^{-1}y.
$$
On the coercivity event $G_m$ of Lemma 4.1, there exists a constant $C>0$ (independent of $m$, $t$, and the draw) such that for all $t\ge0$,
$$
\|A_t-A_0\|\le \frac{C M_4}{m},\qquad \|q_t-q_0\|\le \frac{C M_4}{m},
$$
and uniformly for all $t\in[0,\infty]$,
$$
\big|Y(t)-\Phi_t(A_0,q_0)\big|\le \frac{C}{m}(1+M_2)M_4.
$$
[Mirrored first variations](../formal/MirrorParity.lean#L498-L580) · [Moving-kernel comparison](../formal/SmoothGoodDynamics.lean#L203-L310)
:::

::: {.proof}
Consider the mirror involution $J(a,w)=(-a,w)$. A single-neuron kernel atom $K_\tau(x,x';a,w)$ is even under $J$, whereas for any shared residual $r$ the velocity field satisfies $v(J p)=-J v(p)$ (preserving readout velocity and reversing hidden velocity). Hence the directional derivative of $K_\tau(x,x';p)+K_\tau(x,x';Jp)$ vanishes identically at initialization for every shared residual $r$, including along the actual nonlinear flow and after circle integration in $x$.

Expanding each pair contribution along its parameter displacement—using the uniform bounds on $\sigma',\sigma'',\sigma'''$ in the smooth case and exact linearity of frozen features in $w$ in the frozen case—leaves a quadratic remainder carrying two factors of $m^{-1/2}\int_0^t\|r(s)\|_N\,ds$. On $G_m$, Lemma 4.1 bounds $\int_0^\infty\|r(s)\|_N\,ds\le\|y\|_N/k$, giving $\|A_t-A_0\|\le CM_4/m$ and $\|q_t-q_0\|\le CM_4/m$ uniformly in $t\ge0$.

Now set $p=q_0 A_0^{-1}$, so that $pA_0=q_0$ and $\|p\|\le C M_2$. Along the flow,
$$
\frac{d}{dt}\big(Y(t)-p\,r(t)\big)=-(q_t-pA_t)r(t)=-\big((q_t-q_0)-p(A_t-A_0)\big)r(t).
$$
Integrating from $0$ to $t$ (or $\infty$) and comparing $r(t)$ with $-e^{-tA_0}y$ by variation of constants bounds $|Y(t)-\Phi_t(A_0,q_0)|$ by $C(1+\|p\|)(\|A_t-A_0\|+\|q_t-q_0\|)\int_0^\infty\|r\|_N\,ds\le C'(1+M_2)M_4/m$.
:::

::: {#prop-smooth-bias .proposition title="Static Taylor cancellation, conditional endpoint bias, and exponential-window law"}
Under the hypotheses of Lemma 4.1, there exist constants $b,c,C>0$ independent of width and time such that:

1. for all sufficiently large even $m$, $|c_N(\infty)-s_{m\mid G_m}(\infty)|\le C/m$;
2. for every positive even $m=2L$ and every deterministic $0\le T\le e^{cm}$, $|S_m(T)|\le C/m$. [Static Taylor estimate](../formal/SmoothStaticTaylor.lean#L469-L616) · [Population slope](../formal/SmoothPopulationSlope.lean#L215-L295) · [Two-rate expectation](../formal/SmoothGoodMean.lean#L99-L130) · [Energy estimate](../formal/SmoothEnergy.lean#L340-L467) · [Finite-time law](../formal/SmoothBiasTheorem.lean#L38-L175)
:::

::: {.proof}
Write $\Delta=(A_0-A^*,q_0-q^*)$. Because $(A_0,q_0)$ is the average of $L$ independent Gaussian pair atoms, $\mathbb E[\Delta]=0$ and $\mathbb E[\|\Delta\|^2]\le C/L$. Expanding $\Phi_t(A_0,q_0)$ about $(A^*,q^*)$ on $G_m$ (using the resolvent identity at $t=\infty$ and iterated variation of constants at finite $t$) gives
$$
\Phi_t(A_0,q_0)-\Phi_t(A^*,q^*)=\mathcal L_t(\Delta)+R_t(\Delta),
\qquad |R_t(\Delta)|\le C\|\Delta\|^2,
$$
where $\mathcal L_t$ is a bounded linear functional independent of the draw. Since $\mathbb E[\mathcal L_t(\Delta)]=0$, Cauchy–Schwarz on $G_m^c$ yields
$$
\big|\mathbb E[\mathcal L_t(\Delta)\mathbf 1_{G_m}]\big|=\big|\mathbb E[\mathcal L_t(\Delta)\mathbf 1_{G_m^c}]\big|\le C L^{-1/2}\Pr(G_m^c)^{1/2}\le C' e^{-bm/2}.
$$
Combining this with $\mathbb E[|R_t(\Delta)|\mathbf 1_{G_m}]\le C/L$ and Lemma 4.2 (using uniform Gaussian moment bounds for $\mathbb E[(1+M_2)M_4]$) bounds $|\mathbb E[(Y(t)-\Phi_t(A^*,q^*))\mathbf 1_{G_m}]|$ by $C/m$ at each rate. By rotational invariance, $\Phi_t(A^*,q^*)$ depends on $y$ only through $Q_Ny=1$, so taking $N^2$ times the slow-minus-fast difference and dividing by $\Pr(G_m)\ge1/2$ at $t=\infty$ proves (1).

For (2), note that $\frac{d}{dt}\mathcal L(\theta(t))=-\sum_k(\dot a_k^2+\|\dot w_k\|_2^2/\tau)$ and $\mathcal L(\theta(0))=\|y\|_N^2/2$ is deterministic. By Cauchy–Schwarz, Euclidean parameter displacement over $[0,T]$ is bounded by $C\sqrt T$, which together with the first-derivative bound and Gaussian moments gives an all-seed $L^2$ bound $\mathbb E[(D_m(T)-c_N(T))^2]^{1/2}\le C(1+T)$. Cauchy–Schwarz on $G_m^c$ then bounds the omitted expectation by $C(1+T)e^{-bm/2}\le C'/m$ uniformly for $0\le T\le e^{bm/4}$. Adjusting $C$ to cover the finitely many smaller widths $L\ge1$ establishes (2).
:::

::: {#prop-strata-length .proposition title="Universal polynomial length bounds and unconditional frozen-ReLU endpoint law"}
Fix $N\ge1$, $y\in\mathbb R^N$, and $\tau>0$. For either the globally frozen or live ReLU model, put $B=1+m+\|\theta(0)\|_\infty$ and $\|v\|_\tau^2=\sum_k(v_{a_k}^2+\|v_{w_k}\|_2^2/\tau)$.

1. There exists $C=C(N,y,\tau)>0$ independent of width $m$ and initial state $\theta(0)$ such that every global Clarke trajectory satisfies $\int_0^\infty\|\dot\theta(t)\|_\tau\,dt\le CB^{18}$, converges in parameter space to a finite limit $\theta(\infty)$ with $\|\theta(\infty)\|_\infty\le CB^{18}$, and has circle readout converging to $Y(\infty)$ with $|Y(\infty)|\le CB^{37}$.
2. When $N\ge3$ is odd and $Q_Ny=1$, the globally frozen ReLU model satisfies the unconditional endpoint law $|S_m(\infty)|\le C/m$ for every positive even width $m=2L$. [Physical tangent equations](../formal/StrataDynamics.lean#L700-L740) · [Circle patterns](../formal/StrataPalette.lean#L428-L454) · [Amplitude separation](../formal/StrataGap.lean#L62-L149) · [Finite levels and gradient bound](../formal/StrataProjection.lean#L469-L547) · [Integration against loss decrease](../formal/StrataLength.lean#L256-L364) · [Physical length and endpoint](../formal/StrataEndpoint.lean#L485-L511) · [Frozen endpoint moments](../formal/FrozenEndpointMoment.lean#L188-L267)
:::

::: {.proof}
Rescale $v_j=w_j/\sqrt\tau$ and write $\nu=\big(\sum_j(\dot a_j^2+\|\dot v_j\|_2^2)\big)^{1/2}$, so that $\ell=\|r\|_2^2/(2N)$ satisfies $-\dot\ell=\nu^2$ almost everywhere. Partition hidden vectors by their sign-and-zero pattern on the training grid (at most $G\le 4N+1$ strata: sectors, rays, and origin; for frozen training, the initial mask with full-plane tangent space). Because an absolutely continuous scalar projection has zero derivative almost everywhere on its zero set, the hidden velocity is tangent to its current stratum almost everywhere. Letting $U_g$ have orthonormal columns spanning the stratum tangent space, $b_j=U_g^\top v_j$, and $B_g$ map $b_j$ to the active grid projections of $\sqrt\tau U_g b_j$, one obtains almost everywhere
$$
\dot a_j=-\frac{\langle B_g b_j,r\rangle}{N\sqrt m},
\qquad U_g^\top\dot v_j=-\frac{a_j B_g^\top r}{N\sqrt m},
$$
preserving the balance invariant $a_j^2-\|v_j\|_2^2$.

Define $A_g=(\sum_{j\in g}a_j^2)^{1/2}$ and $F_g=B_g\sum_{j\in g}a_j b_j/\sqrt m$. The group equations imply $A_g\|B_g^\top r\|_2\le N\sqrt m\,\nu$ and $|\langle r,F_g\rangle|\le NA_g\nu$, while balance bounds $\|F_g\|_2\le M A_g$ whenever $A_g\le1$ with $M\le CB^2$. For $0<\nu<1$, dividing $[1/4,3/8]$ into $G+1$ subintervals of width $d=1/[8(G+1)]$ yields an exponent $p$ separating all strata into *strong* groups ($A_g\ge\nu^p$) and *weak* groups ($A_g\le\nu^{p+d}$). Let $S$ be the sum of the ranges of $B_g$ over strong groups and set $r_*=-P_{S^\perp}y$ (ranging over finitely many possible subspaces $S$). Then $\|P_S r\|_2\le C\nu^{1-p}$, weak groups with $B_g^\top r_*\ne0$ satisfy $A_g=O(\nu)$ below a small-speed cutoff $\delta$, and the remaining weak outputs are orthogonal to $r_*$. Expanding $e=r-r_*=P_S r+P_{S^\perp}W$ yields the Łojasiewicz-type level inequality
$$
\Big|\ell-\frac{\|r_*\|_2^2}{2N}\Big|\le K\nu^{1+d}
$$
whenever $\nu\le\delta$. Tracking polynomial powers of $B$ gives $\mathcal L(\theta(0))\le CB^6$, $\delta^{-1}\le CB^8$, and $K^{1/(1+d)}\le CB^{12}$. Integrating $\nu\,dt=-d\ell/\nu$ against the finitely many critical levels (integrable since $1/(1+d)<1$) and using $\ell(0)/\delta$ on $\{\nu>\delta\}$ bounds the total length by $CB^{18}$. Since the network output is quadratic in $\theta$ and $m\le B$, we obtain $|Y(\infty)|\le CB^{37}$, proving (1).

For (2), Gaussian moments of $B^{37}$ bound the frozen endpoint error in $L^2$ by $C L^{38}$. Since $\Pr(G_m^c)\le 4N^2e^{-bm}$, Cauchy–Schwarz on $G_m^c$ adds at most $C L^{38}e^{-bm/2}=O(1/m)$ to the restricted bound of Proposition 4.3, yielding $|S_m(\infty)|\le C/m$ for all $L\ge1$.
:::

::: {#prop-counterexample .proposition title="Nonintegrable infinite-time contrast for a bounded smooth activation"}
On $N=3$ with $y_i=1+\cos(2\pi i/3)$, there exists $\sigma\in C^\infty(\mathbb R)$ with all derivatives uniformly bounded and strictly positive-definite population Grams at $\tau\in\{1/2,2\}$ such that for every integer $b\ge8$ (width $m=6b$), there is a measurable event $E_b$ of Gaussian draws on which both rates converge and interpolate, yet
$$
\mathbb E\big[(D_{6b}(\infty))_+\,\mathbf 1_{E_b}\big]=+\infty,
$$
and in particular $D_{6b}(\infty)$ is not integrable. [Activation](../formal/ActivationBands.lean#L28-L297) · [Gram witness](../formal/CounterPopulationGram.lean#L149-L167) · [Radial estimate](../formal/CounterRadialDrop.lean#L68-L100) · [Signed Gaussian endpoint](../formal/SmoothCounterexampleLink.lean#L219-L317)
:::

::: {.proof}
Construct $\sigma(u)=\psi_0(u)+\sum_{k=0}^\infty \psi_k(u)$ from a central smooth bump $\psi_0$ of positive mass and disjoint smooth bands $\psi_k$ centered at $R_k=1000\cdot 10^k$, where $\psi_k$ is affine near $R_k$ with height $\delta_k=e^{-R_k^4}$ and slope $\delta_k^3$, multiplied by fixed smooth cutoffs so that $\sup_u|\sigma^{(n)}(u)|<\infty$ for every $n\ge0$. Open sets of hidden vectors activating $\psi_0$ at only one of the three grid nodes have positive Gaussian probability and certify strict positive definiteness of $A^*$ at both rates.

At width $m=6b$ ($b\ge8$), assign $b$ mirrored pairs to each grid node and let $E_b=\bigcup_{k=0}^\infty B_{b,k}$ where the disjoint Gaussian box $B_{b,k}$ places the hidden vectors of node $i$'s group near $R_k x_i$ and keeps initial readout weights bounded. On $B_{b,k}$ the three groups decouple, stay inside their affine bands for all $t\ge0$, and converge to interpolating endpoints whose readout weights reach scale $\delta_k^{-1}$ while the fast rate ($\tau=2$) pushes the hidden radius strictly farther than the slow rate ($\tau=1/2$) by an amount bounded below at fixed $b$. Because the angular pushforward density of $w\cdot x(u)$ at radius $\rho$ is $(\pi\sqrt{\rho^2-u^2})^{-1}$, which decreases in $\rho$, the circle average of $\psi_0$ and earlier bumps decreases strictly with $\rho$, while the current band perturbs the radial derivative by only $O(\delta_k)$. Accounting for terminal readout differences yields $D_{6b}(\infty)\ge c_b/(\delta_k R_k^2)$ on $B_{b,k}$, while $\Pr(B_{b,k})\ge c_b' e^{-C_b R_k^2}$. Since $\delta_k^{-1}=e^{R_k^4}$ dominates $e^{C_b R_k^2}$, summing over $k$ yields $\mathbb E[(D_{6b}(\infty))_+\mathbf 1_{E_b}]=+\infty$.
:::

::: {.proof title="Proof of Theorem 1"}
Part (1) follows from Lemma 4.1 and Proposition 4.3 (with global existence of measurable ODE flows given by Picard–Lindelöf continuation on the smooth vector field). Part (2) follows from Proposition 4.3 and Proposition 4.4(2). Part (3) is Proposition 4.4(1). Part (4) is Proposition 4.5, whose activation satisfies all hypotheses of part (1).
:::
