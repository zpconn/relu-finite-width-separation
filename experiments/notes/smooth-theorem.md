# Smooth and globally frozen gates: a finite-width upper bound

Fix an odd grid of size $N$, a fixed target $y$ of grid mean one and a finite set of positive hidden rates $\tau$. The readout rate is one. Assume either that $\sigma\in C^3(\mathbb R)$ has bounded first, second and third derivatives, or that each neuron uses its initial ReLU gate at every training and prediction input. Assume the population training Gram at each rate is positive definite. Constants below can depend on the grid, target, rates and activation. Width $m$ is even for mirrored initialization.

Let $Q_N$ be grid averaging, $Q$ circle averaging, $X=1-Q_N f_0$, $Y_\tau(t)=Q f_{\tau,t}$, and $D(t)=N^2(Y_{1/2}(t)-Y_2(t))$. A Gaussian mirrored draw has $m/2$ independent triples $(a,w)$ and their partners $(-a,w)$, so $X=1$. An ordinary draw has $m$ independent triples. Let $c_N(t)$ be the infinite-kernel slope at the same time and $c_N=c_N(\infty)$.

**Theorem 1.** For either initialization, any fixed $L<\infty$, and all deterministic $0\le t\le m^L$,

$$
\left|\,\frac{\mathbb E[X D(t)]}{\mathbb E[X^2]}-c_N(t)\right|\le C_L/m .
\tag{1}
$$

Write $\lambda>0$ for the smallest population Gram eigenvalue over the rates, including the $1/N$ training normalization. At $t\ge(\log m)/\lambda$ in this range, (1) also holds with $c_N$. In particular this is an unconditional $O_N(1/m)$ expectation bound for a sequence of training endpoints approaching interpolation. For a fixed horizon $H$, the appropriate reference is $c_N(H)$; replacing it by $c_N$ adds a generally nonzero kernel tail of order $O_N(e^{-\lambda H})$.

For globally frozen ReLU, (1) also holds at the literal infinite-time endpoint with the full, unconditional Gaussian law, for both mirrored and ordinary draws. The polynomial path-length argument in Section 4 removes the rare-event restriction in this case.

For every $k$ there are good initializations of probability $1-O_k(m^{-k})$ on which interpolation limits exist. The same $O(1/m)$ comparison to $c_N$ holds for the conditional slope on this event, including at infinite time. In the mirrored case the empirical kernel and its population row each move by at most $C/m$ uniformly in time on this event, pathwise. The coefficient of their first variation cancels identically on every mirrored draw. All statements bound the magnitude of a signed shift from above. Existence of a nonzero limiting $1/m$ coefficient would be a further result. [Frozen-gate evidence](../frozen/README.md) · [Smooth-flow measurements](activation_flow.md)

## 1. Normalization and drift identity

For a unit input $u$, put $h_j(u)=\sigma(w_j\cdot u)$, or $h_j(u)={\bf1}_{w_j(0)\cdot u>0}\,w_j\cdot u$ with global freezing. Gradients of $h$ below are with respect to the current $w$. Write $\epsilon=m^{-1/2}$, $f=\epsilon\sum_j a_j h_j$, $r=f|_{\rm grid}-y$ and $\|r\|^2=Q_N r^2$. With $\theta=(a,w)$ introduce

$$
V_{\theta,l}=(h(x_l),\tau a\nabla h(x_l)),\quad
\psi_{\theta,uv}=h(u)h(v)+\tau a^2\nabla h(u)\cdot\nabla h(v),\quad
T_{\theta,uvl}=D_\theta\psi_{\theta,uv}\, V_{\theta,l}.
$$

Each frozen neuron's mask is held fixed in this differentiation. A bar means the mean over actual neurons. The ODE and its kernel derivative are exact:

$$
\dot\theta_j=-\epsilon Q_N^l(r_l V_{\theta_j,l}),\qquad
\frac{d}{dt}\bar\psi_{uv}=-\epsilon Q_N^l(r_l\bar T_{uvl}).
\tag{2}
$$

In ordinary matrix coordinates $K_{ij}(t)=\bar\psi_{x_ix_j}/N$, $q_i(t)=Q^u\bar\psi_{u x_i}/N$. Consequently $\dot r=-K(t)r$, $\dot Y=-q(t)r$. The population objects are $K=\mathbb E K(0)$, $q=\mathbb E q(0)$; put $K_0=K(0),q_0=q(0)$. Quantities for different rates always use their own $K,q$. Fixed $N$ makes bounds on the relevant entries equivalent up to constants to bounds in the induced operator norms. Circle integration commutes with differentiation on bounded-time trajectories by the bounds in Section 2. These identities also recover the projected observable used in the predecessor. [Circle study, sections 7.3–7.4](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/paper/paper.md)

For reflection $P(a,w)=(-a,w)$, $\psi_{P\theta}=\psi_\theta$ and $V_{P\theta,l}=-P V_{\theta,l}$, hence $T_{P\theta,uvl}=-T_{\theta,uvl}$. Thus $\bar T(0)=0$ simultaneously for all $u,v,l$ in the mirrored model. This also cancels the $O(\epsilon)$ kernel variation evaluated at any fixed leading residual trajectory, for every pair: its two first displacements are integrals of $V_{\theta,l}$ and $-P V_{\theta,l}$ with the same scalar residuals. It is unnecessary to assume an analytic Taylor series in $\epsilon$. In the ordinary model $\mathbb E T_{\theta,uvl}(0)=0$; the residual is generally correlated with the sign of $a$ and is retained in (2).

## 2. Quantitative pathwise bound

Let $B_j=1+|a_j(0)|+\|w_j(0)\|$, $M=m^{-1}\sum B_j^4$, $R=\|r(0)\|$, $U(t)=\int_0^t\|r(s)\|ds$. At current norm $b=1+|a|+\|w\|$, the assumptions give
$$
|h|\le C b,\quad \|\nabla^s h\|\le C\ (1\le s\le3),\quad
\|V\|+\|DV\|\le Cb,\quad
|\psi|+\|D\psi\|+\|D^2\psi\|\le Cb^2 .
$$
In particular $|T|+\|DT\|\le Cb^3$. For global freezing these hold uniformly in the fixed mask. Equation (2) and scalar Gronwall give $b_j(t)\le B_j e^{C\epsilon U(t)}$, and the displacement is at most $B_j(e^{C\epsilon U(t)}-1)$. If $\epsilon U\le1$ then
$$
|\bar T(t)-\bar T(0)|\le C M\epsilon U(t).
$$
The same bound holds for the population-row integrals. Define $F=\max|\bar T(0)|$ over the training triples and the finitely many entries $Q^u\bar T_{u x_i l}(0)$ of the integrated row. Integrating (2) once gives
$$
\delta(t):=\sup_{s\le t}\big(\|K(s)-K_0\|+\|q(s)-q_0\|\big)
 \le C\{\epsilon F U(t)+M\epsilon^2 U(t)^2\}.
\tag{3}
$$
In particular $F=0$ for mirrored draws. In the ordinary model $\mathbb E F^2=O(1/m)$ by independence, centering, finite second moments and finite $N$. This bound concerns an integrated population row and finitely many grid entries. It requires no empirical process supremum.

Choose a fixed $M_*>2\mathbb E B^4$. The good event $G$ imposes $M\le M_*$, $\|K_0-K\|\le\lambda/4$ at every rate, and $\epsilon R\le d$, with a sufficiently small constant $d>0$. All required moments exist. For a centered empirical mean of independent variables with finite $2k$-th moments, its $2k$-th moment is $O_k(m^{-k})$: expand the product and discard all index patterns with a singleton. Mirroring uses $m/2$ independent pairs. Apply this estimate entrywise to the Gram and to $M-\mathbb E M$. In the ordinary model the same expansion for the centered summands of $f_0(x_i)$ shows $\sup_m\mathbb E R^p<\infty$ for every fixed $p$. Under mirroring $R=\|y\|$. Thus $\mathbb P(G^c)\le C_k m^{-k}$ for every $k$.

On $G$, as long as $\|K(s)-K_0\|\le\lambda/4$, energy decay of $r$ gives $\|r(t)\|\le R e^{-\lambda t/2}$ and $U\le 2R/\lambda$. Here $F\le C M_*$. Choose $d$ so that this bound implies $\epsilon U\le1$ and the right side of (3) is strictly less than $\lambda/4$. Continuity closes the bootstrap for all time. The absolutely integrable neuron velocities give terminal parameters and $r(\infty)=0$ on $G$.

Let $r^0(t)=e^{-K_0t}r(0)$, and $Y^0$ be the output under this empirical frozen kernel, starting at $Y(0)$. On $G$, integrate
$$
r(t)-r^0(t)=-\int_0^t e^{-K_0(t-s)}(K(s)-K_0)r(s)\,ds .
$$
The $L^1$ norm of this difference is at most $C\delta(\infty)R$. Since $\|q_0\|\le C M_*$, integration of the output equation gives, uniformly over $t\in[0,\infty]$,
$$
|Y(t)-Y^0(t)|\le C R\delta(\infty)
 \le C\{\epsilon F R^2+\epsilon^2 M_*R^3\}.
\tag{4}
$$
For mirrored pairs (3) and (4) are pathwise $O(1/m)$. For ordinary initialization $\mathbb E[{\bf1}_G |X|\,|Y-Y^0|]\le C/m$: apply Cauchy–Schwarz to $F$ and $|X|R^2$, then the uniform moments of $R,X$. This is where the residual-to-readout correlation enters the dynamical estimate.

## 3. Static comparison and Gaussian regression

Set $P_t(K,q)=q\int_0^t e^{-Ks}ds$, including $P_\infty=qK^{-1}$ for positive definite $K$. The empirical frozen-kernel correction to $Y(0)$ is $P_t(K_0,q_0)(y-f_0)$. The rotation-invariant population kernel is circulant and $q$ is constant on the grid. Thus $P_t(K,q)=b_\tau(t){\bf1}^\top/N$; in particular the population-kernel contrast for the *same* initial function is $D_{\rm ker}(t)=c_N(t) X$, with $c_N(t)=N^2(b_{1/2}(t)-b_2(t))$. The initial population readout cancels from the paired contrast.

Expand $P_t$ at the population pair in the direction $(K_0-K,q_0-q)$. Its linear part $L_m$ is centered and has second moment $O(1/m)$, uniformly in $t$. Here and below the moment is of a row norm squared. On $G$ the Taylor remainder is at most $C(\|K_0-K\|+\|q_0-q\|)^2$. To see uniformity, insert a single matrix perturbation in the exponential via Duhamel, then insert two in both orders for the second derivative. Their norms at time $s$ are bounded by $s e^{-3\lambda s/4}\|E\|$ and $s^2e^{-3\lambda s/4}\|E_1\|\|E_2\|$ along the segment between $K$ and $K_0$. Integration over $s\ge0$ is finite, and the row occurs linearly. The fourth moments of the two empirical deviations are $O(m^{-2})$, so the expected remainder on $G$, even after multiplication by $|X|\,\|y-f_0\|$, is $O(1/m)$.

For mirrored draws $X=1,\ f_0=0$, so the untruncated expectation of $L_m(y-f_0)$ vanishes. In the ordinary model condition on all $(|a_j|,w_j)$. The empirical $K_0,q_0,L_m$ are fixed under this conditioning, including with frozen gates. The signs are independent and unbiased. With $v={\bf1}/N$ and $H_j=(h_j(x_i))_{i=1}^N$,
$$
\mathbb E_{\rm signs}[X(y-f_0)]=y+C_m v,\qquad
 C_m=\frac1m\sum_j a_j^2 H_j H_j^\top .
$$
Hence $\mathbb E[X L_m(y-f_0)]=\mathbb E[L_m(C_m-\mathbb E C_m)v]=O(1/m)$ by Cauchy–Schwarz. The untruncated linear expression has uniformly bounded moments of every fixed order, so restricting it to $G$ changes this estimate by $O_k(m^{-k})$ for every $k$. These calculations avoid assuming the signs remain independent after conditioning on $G$. Together with (4), they yield
$$
|\mathbb E[{\bf1}_G X(D(t)-c_N(t)X)]|\le C/m
\quad(0\le t\le\infty).
\tag{5}
$$
The conditional denominator $\mathbb E[X^2{\bf1}_G]$ stays bounded below since $\mathbb E X^2\ge1$ and $X$ has uniformly bounded fourth moment. This proves the claimed conditional slope estimates.

## 4. Exceptional seeds, deterministic horizons and interpolation

For every initialization the loss is $\|r\|^2/2$. In coordinates $p=(a,w/\sqrt{\tau})$ the parameter ODE is Euclidean gradient descent. The energy identity gives $\int_0^t\|\dot p\|_2^2 ds\le R^2/2$, whence $\|p(t)-p(0)\|_2\le R\sqrt{t/2}$. Local Lipschitz regularity and this bound give global existence at finite times for every seed. For all unit inputs, linear activation growth and the first derivative bound imply $\|\nabla_p f(p)\|_2\le C(1+\|p\|_2/\sqrt m)$, including frozen masks. Integration along the line segment between initial and final parameters bounds
$$
|Y(t)-Y(0)|\le C\{1+\|p(0)\|_2/\sqrt m+ R\sqrt{t/m}\} R\sqrt t .
\tag{6}
$$
For $t\le m^L$ the second moment of the right side multiplied by $|X|$ grows at most polynomially in $m$. By Cauchy–Schwarz and the arbitrarily high polynomial rate for $\mathbb P(G^c)$, the exceptional contribution to $\mathbb E[X(D(t)-c_N(t)X)]$ is $O_L(1/m)$ (indeed superpolynomially small). Combining with (5) proves (1). Finally $\|P_t-P_\infty\|\le C e^{-\lambda t}$, establishing the logarithmic-horizon assertion.

An unconditional infinite-time extension follows if the endpoints exist almost surely and $|X D(\infty)|$ has some $1+\eta$ moment bounded by a polynomial in $m$, for fixed $\eta>0$. Hölder's inequality then makes the exceptional expectation negligible. Equivalently one may prove directly that $\mathbb E[|X D(\infty)|{\bf1}_{G^c}]=O(1/m)$. The finite-time estimate (6) alone does not provide either infinite-time assertion. This extra tail hypothesis is essential for the general smooth class. An explicit bounded smooth activation with every derivative bounded and a positive definite three-node Gram gives an infinite positive-part expectation for the mirrored *paired difference* on disjoint rare events at widths divisible by six. Both copies interpolate on these events. [Smooth endpoint counterexample](smooth_endpoint_counterexample.md)

The theorem's unconditional comparison concerns population means and the population regression slope. An individual random sample regression estimator has sampling error.

### Why nondegeneracy and exceptional sets matter

Even a bounded $C^\infty$ activation can have rank-one or zero population kernel (use a constant activation). The interpolating inverse in the statement of a universal theorem then need not exist. Even with a strictly positive definite population kernel, a finite empirical Gram may be singular with positive probability. Take a nonnegative smooth bump supported in $(1,1+\delta)$, positive at $z_*$ sufficiently close to one that $z_*\max_{i\ne j}(x_i\cdot x_j)<1$. Hidden vectors in an open neighborhood of $z_*x_i$ activate node $i$ alone, so the population feature Gram is positive definite. Yet all independent initial hidden vectors fall inside the unit disk with positive probability at every finite $m$. On that event all grid features and gradients vanish, and a nonzero target cannot be interpolated. This example shows why a proof using the empirical inverse on every seed, or asserting interpolation almost surely for every smooth activation, fails. Its bad event has exponentially small probability and does not contradict (1).

### All-seed endpoint existence under global freezing and mirroring

For frozen masks an extra structure gives almost-sure endpoint existence, possibly with a residual orthogonal to the representable grid features. Partition neurons by training mask $g$ and let $X_g$ have rows $g_i x_i^\top$. The common dynamics in each group are linear in coordinates $z=(a,w/\sqrt\tau)$ with generator $\left(\begin{smallmatrix}0&v^\top\\v&0\end{smallmatrix}\right)$ for a shared two-vector $v(t)$ proportional to $X_g^\top r(t)$. The corresponding fundamental matrix $U_g(t)$ preserves ${\rm diag}(1,-1,-1)$; differentiating $U_g^\top J U_g$ proves this, and invertibility gives $U_g J U_g^\top=J$. In particular $(U_g)_{00}^2\ge1$. For a mirrored initial pair the first coordinates after transformation satisfy
$$
a_+(t)^2+a_-(t)^2=2(U_g)_{00}^2 a(0)^2+
2\big((U_g)_{0,1:} w(0)/\sqrt\tau\big)^2\ge 2a(0)^2 .
$$
The hidden part of the training kernel therefore gives the lower bound
$$
 K(t)\succeq \frac{\tau}{mN}\sum_g\Big(\sum_{j\in g}a_j(0)^2\Big)X_g X_g^\top .
$$
Almost surely each occupied group has positive initial readout mass. The fixed right side is positive definite on $\mathcal R=\sum_{g\ {\rm occupied}}\operatorname{im} X_g$. Every grid output belongs to $\mathcal R$. Only the projection of $r$ onto $\mathcal R$ enters the velocities; it decays exponentially at that draw's smallest positive eigenvalue. Thus every trajectory has finite parameter limits almost surely under this initialization, with grid endpoint equal to the projection of $y$ onto $\mathcal R$. This proof establishes existence; its draw-dependent rate can approach zero on rare sector configurations. Taking expectations of its inverse would require an additional bound. The polynomial bound below removes this inverse-moment problem.

### Unconditional infinite-time extension for global freezing

The [polynomial path-length theorem](endpoint_integrability.md) applies to the frozen model with one change in its finite list of matrices. Label each neuron permanently by its **initial** training mask $g$, use the full hidden coordinate $b_j=v_j\in\mathbb R^2$ irrespective of its current stratum, and set $B_g=\sqrt\tau\,\operatorname{diag}(g)X_{\rm grid}$. Here $X_{\rm grid}$ has rows $x_i^\top$. The grid contribution is exactly $a_j B_g b_j/\sqrt m$, and both smooth parameter velocities are $-m^{-1/2}(b_j^\top h_g,a_j h_g)$ in block notation, $h_g=B_g^\top r/N$. These are precisely the hypotheses of the algebraic compression in that theorem. Its balance invariant and energy identity hold identically; all initial masks belong to a finite list independent of width. Thus every frozen trajectory has total length at most a fixed polynomial in $m,\|\theta(0)\|$, without requiring any rank condition on the empirical Gram.

For the globally frozen circle readout, $|Y|\le \sqrt\tau\|\theta\|^2/(2\pi\sqrt m)$ in normalized parameters: the circle mean per initial unit direction is its dot product with the current hidden vector divided by $\pi$, and a zero initial vector contributes zero. Polynomial Gaussian moments, the extra factor $X$ for ordinary initialization, and the good-event failure bound imply $\mathbb E[|X D(\infty)|{\bf1}_{G^c}]=O_k(m^{-k})$ for every $k$. Applying (5) proves the unconditional endpoint result at $t=\infty$. The same polynomial endpoint size bound applies to frozen training followed by live population evaluation; the first-order kernel cancellation proof for that different readout still fails near the radial origin.

Gates fixed at training points alone leave a live ReLU population norm $\|w\|/\pi$. Its derivatives are singular near $w=0$. The uniform population-row derivative estimates in Section 2 require global freezing. Squared ReLU requires a separate estimate, given next. The measured finite-width exponents are experimental statements. [Readout localization](../frozen/README.md) · [Activation comparisons](activation_flow.md)

## 5. A continuously differentiable kink: mirrored squared ReLU

**Corollary.** For $\sigma(z)=(z_+)^2$ under mirrored Gaussian initialization and the same positive population Gram hypothesis, (1) and the conditional infinite-time expected comparison (5) hold. The proof controls the expected dynamical shift from the empirical interpolant. It need not give a uniform $C/m$ bound on every draw satisfying the smooth-case good event.

Here $h=(z_+)^2$, $\nabla_w h=2z_+u$. The loss gradient is locally Lipschitz. The kernel atom is continuous and piecewise polynomial, of total degree at most four. Extend the formula for $T$ to each gate boundary by assigning the derivative of $z_+$ there to zero. Along each absolutely continuous scalar path $z(t)$, the derivative of $z_+$ equals ${\bf1}_{z>0}\dot z$ for almost every time, since $\dot z=0$ almost everywhere on the level set $z=0$. Thus the time-integrated form of (2) still holds. Fubini gives the same identity for a population integration variable. The extension preserves oddness in $a$.

Use a good event with the Gram condition above, bounded empirical sixth moment of $B_j$, and $\max B_j\le m^{1/8}$. Its complement still has probability $O_k(m^{-k})$ for every $k$, by Gaussian tails and the centered-moment bound. Now $\|V\|\le Cb^2$, so $b_j(t)\le B_j/(1-C\epsilon B_j U(t))$ as long as the denominator is positive. Since $R=\|y\|$ is deterministic, the bootstrap of Section 2 still closes: while $U\le2R/\lambda$, each $b_j\le2B_j$ for sufficiently large $m$, $|T|\le C B_j^5$, and $\delta\le C\epsilon U\,m^{-1}\sum B_j^5<\lambda/4$. In particular the displacement stays below $C\epsilon B_j^2$ at all times.

Off gate boundaries $T$ is piecewise polynomial of degree at most five, with $\|DT\|\le C b^4$. The line segment from the initial parameters to time $t$ can cross a boundary for $u,v,x_l$ only if one of the three initial projections satisfies $|w_j(0)\cdot e|\le C\epsilon B_j^2$. On a common piece, increments in $T$ are bounded by $C\epsilon B_j^6$. Otherwise the crude bound $C B_j^5$ suffices. For any fixed unit direction $e$, Gaussian initialization gives
$$
 \mathbb E\big[B_j^5{\bf1}_{|w_j(0)\cdot e|\le C\epsilon B_j^2}\big]\le C'\epsilon .
\tag{7}
$$
Indeed $z=w(0)\cdot e$ is standard normal independent of $D=1+|a(0)|+\|\operatorname{proj}_{e^\perp}w(0)\|$, and $B\le D+|z|$. Except on the Gaussian tail $|z|>(4C\epsilon)^{-1}$, the tube condition implies $|z|\le4C\epsilon D^2$. Integrating the bounded density of $z$ over this interval bounds the weighted integral by $C_1\epsilon\,\mathbb E[D^2(D+C_2\epsilon D^2)^5]$, which is $O(\epsilon)$. The complementary tail contributes $o(\epsilon)$. The constants are uniform in $e$, so Tonelli gives the same bound for a population direction averaged over the circle.

On the good event the width-averaged reflected $T(0)$ still vanishes. The estimates on $T(t)-T(0)$ above hold uniformly in time there. Using (7) for the finitely many grid directions and integrated row bounds gives $\mathbb E[{\bf1}_G\delta(\infty)]\le C\epsilon^2$ from (2), as $U\le2R/\lambda$. The Duhamel estimate (4) and static expansion in Section 3 now apply in expectation. On exceptional initializations, the finite-time energy estimate still bounds the parameter norm. The crude growth bound $|Y(t)|\le C m^{-1/2}\|p(t)\|_2^3$ suffices in place of (6), giving polynomial moments for polynomial horizons. This proves the corollary. Continuity of $\sigma'$ makes the *kernel atom* continuous at a face, even though its directional derivative can jump. The discontinuous gate of ordinary ReLU requires a different argument.

## Algebra checks

The companion script evaluates the drift tensor against complex-step directional derivatives, checks its parity for asymmetric evaluation inputs and nonunit rates, enumerates all readout sign choices for a fixed empirical design, and composes noncommuting frozen-sector generators to check the Lorentz identity and mirrored readout inequality. These numerical checks exercise the formulas used above. [Runnable checks](../smooth_theorem_check.py)

Run the commands from the `experiments/` directory.

```sh
python smooth_theorem_check.py
```
