# Polynomial bounds on the circle mean at infinite time

Fix the grid, its size $N$, the target vector $y$, and $\tau>0$. For the two-layer bias-free ReLU model write $v_j=w_j/\sqrt\tau$, $\theta_j=(a_j,v_j)$ and

$$
 f_i=\frac{\sqrt\tau}{\sqrt m}\sum_{j=1}^m a_j(v_j^\top x_i)_+,
 \qquad L(\theta)=\frac{\|f-y\|_2^2}{2N}.
$$

The normalized coordinates give Euclidean Clarke gradient flow $\dot\theta\in-\partial^C L(\theta)$. All vector and matrix norms below are Euclidean and Frobenius, respectively, except for explicitly designated operator norms.

**Theorem.** There are finite constants $C,k$ depending on the fixed grid, $y$, and $\tau$ such that every global absolutely continuous solution satisfies

$$
\int_0^\infty\!\|\dot\theta(t)\|\,dt
\ \le\ C(1+m+\|\theta(0)\|)^k.
$$

Hence $\theta(t)$ has a finite limit. Its population circle mean $Y(\infty)=\sum_j a_j(\infty)\|w_j(\infty)\|/(\pi\sqrt m)$ is bounded by a polynomial in $m$ and $\|\theta(0)\|$ with constants depending on the same fixed data. The endpoint may have positive training loss.

## Reduction at a time of differentiability

Stratify the hidden plane by the signs of its $N$ projections, including their zero sets. For a stratum $g$, let $U_g$ have orthonormal columns spanning its tangent space, the intersection of the hyperplanes indexed by its zero projections. Interior sectors have two columns, open rays one, and the origin zero. Let $X$ be the matrix of input rows and set $B_g=\sqrt\tau\,\operatorname{diag}(1_{g>0})XU_g$. When $v_j$ lies in $g$, put $b_j=U_g^\top v_j$. Its contribution to $f$ is $a_j B_g b_j/\sqrt m$.

An absolutely continuous scalar function has derivative zero almost everywhere on its zero set. Applying this to the finitely many projections gives $\dot v_j\in\operatorname{im} U_g$ almost everywhere when $v_j\in g$. Every choice of the Clarke gradient has the same tangent projection on this stratum, since changing a gate at a zero projection changes its hidden gradient only along a normal. Thus for almost every time, with $r=f-y$ and $h_g=B_g^\top r/N$,

$$
  \dot a_j=-h_g^\top b_j/\sqrt m,\qquad
  U_g^\top\dot v_j=-a_jh_g/\sqrt m.
$$

The formulas assert identities of instantaneous tangent components and require no interval on which the stratum stays fixed. They imply $-\dot L=\|\dot\theta\|^2$ almost everywhere and conservation of $d_j=a_j^2-\|v_j\|^2$. In particular $\|f\|\le\|y\|+\sqrt{2NL(0)}$, and $L(0)$ is bounded by a polynomial in $1+m+\|\theta(0)\|$.

Partition neurons at this time according to $|a_j|\ge1$ or $|a_j|<1$. For the first group form the subspace $S$ spanned by all the columns of $B_g$ for represented stratum types. Fix an orthonormal frame $E_S$ for each possible $S$. The number of possible subspaces is finite for fixed inputs. The total first-group output is $E_S z$ where $z$ is its orthonormal coordinate vector.

For the second group define $p_j=(a_j,b_j)$ and

$$
 Q_g=\frac1{\sqrt m}\sum_{j\in g,\ |a_j|<1} p_jp_j^\top,
 \qquad V_g=Q_g^{1/2}.
$$

Each $V_g$ is at most $3\times3$. The original loss equals the value at $(z,(V_g)_g)$ of the polynomial

$$
 P_S(z,(V_g)_g)=
 \frac1{2N}\left\|E_Sz+
   \sum_g B_g [V_g V_g^\top]_{b,a}-y\right\|^2.
$$

Here $[\,]_{b,a}$ denotes the hidden-coordinate block of the readout column. We treat the entries of $V_g$ as independent real variables when taking gradients of this polynomial. Only its evaluation point uses the positive square root. Its degree is at most four. Its domain dimension, coefficients, and the finite list of all such polynomials are independent of width.

**Radius bound.** Let $D=\max_j|d_j|\le\|\theta(0)\|^2$. For $|a_j|<1$ we have $\|v_j\|\le\sqrt{1+D}$. Consequently $\sum_g\|V_g\|_F^2\le\sqrt m(2+D)$. The norm of the total small-readout output is at most $\max_g\|B_g\|_{op}\sqrt m\sqrt{1+D}$. The large-readout output equals $f$ minus this bounded vector. Thus $\|(z,(V_g)_g)\|\le R$ for a polynomial $R$ in $1+m+\|\theta(0)\|$, uniformly in time.

**Gradient bound.** The $z$ derivative is $E_S^\top r/N$. The sum of $B_gB_g^\top$ over the distinct stratum types represented by $|a_j|\ge1$ has range $S$. Its least positive eigenvalue has a positive lower bound across the finite list of subsets with nonzero range. Hence

$$
 \|E_S^\top r/N\|^2
 \le C_N\sum_{g\,\mathrm{represented}}\|h_g\|^2
 \le C_N m\sum_{j:\,|a_j|\ge1}\|\dot v_j\|^2.
$$

If $S=0$, its contribution is zero. For the other variables let $T_g(a,b)=(h_g^\top b,ah_g)$. The derivative of $P_S$ in the column $V_{g,k}$ is $T_gV_{g,k}$. Therefore

$$
 \sum_g\|\nabla_{V_g}P_S\|_F^2
 =\sum_g\operatorname{tr}(T_g Q_g T_g^\top)
 =\frac1{\sqrt m}\sum_{j:\,|a_j|<1}\|T_g p_j\|^2
 =\sqrt m\sum_{j:\,|a_j|<1}\|\dot\theta_j\|^2 .
$$

The two estimates imply $\|\nabla P_S\|\le C_N\sqrt m\|\dot\theta\|$ at the chosen evaluation point. Neither the point nor $S$ has to vary differentiably with time.

## From a bounded polynomial model to path length

Let $\mathcal C$ consist of $0$ and the numbers $\operatorname{dist}(y,V)^2/(2N)$ where $V$ is spanned by any subset of the stratum matrices. This finite set contains every critical value of every $P_S$. At a critical point the residual is perpendicular to $S$. For each stratum represented by a surrogate column with nonzero readout, the derivative in its hidden block gives $h_g=0$. Groups with every surrogate readout zero contribute zero output. Consequently the output lies in the span $V$ of $S$ and the represented matrices, and its residual is perpendicular to $V$. Its loss is $\operatorname{dist}(y,V)^2/(2N)$.

There is a rational $q<1$ in $(0,1)$ which works in the local polynomial gradient Łojasiewicz inequality at every critical point of the finite list of polynomials. Indeed the degree and dimension bounds give a uniform exponent after translating any critical point to the origin and subtracting the critical value. Raising a local exponent weakens the inequality in a neighborhood with value difference below one. Constant polynomials give a zero left side. [D’Acunto and Kurdyka, *Explicit bounds for the Łojasiewicz exponent in the gradient inequality for polynomials*](https://cs.nyu.edu/~exact/pap/mesh/Kurdyka_EffectiveGradientIneq.pdf)

For each radius $R\ge1$, the supremum over the ball of

$$
  \frac{\operatorname{dist}(P_S(x),\mathcal C)^q}{\|\nabla P_S(x)\|}
  \quad\text{at points with }\nabla P_S(x)\ne0
$$

is finite. An unbounded sequence in that ball would have a convergent subsequence, whose limit would be a critical point; the local inequality there bounds the ratio since its value is in $\mathcal C$. Taking the maximum over $S$ and adjoining 1 yields a positive semialgebraic function of $R$ by real quantifier elimination (the exponent is rational). A univariate semialgebraic function has at most polynomial growth at infinity, for example by its eventual algebraic Puiseux expansion. We obtain constants $C,k$ with $\mathrm{dist}(P_S(x),\mathcal C)^q\le C(1+\|x\|)^k\|\nabla P_S(x)\|$. [Coste, *An Introduction to Semialgebraic Geometry*](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf)

At almost every time the reduction now gives

$$
 \operatorname{dist}(L(t),\mathcal C)^q
 \le M\|\dot\theta(t)\|,\qquad
 M=C\sqrt m\,(1+R)^k .
$$

At times with $L(t)\in\mathcal C$, its derivative vanishes almost everywhere on the union of those finitely many level sets. Energy dissipation therefore gives zero speed there almost everywhere. At all remaining times multiply the last bound on inverse speed by $-\dot L=\|\dot\theta\|^2$ and integrate. Monotone change of variable in the absolutely continuous loss yields

$$
 \int_0^T\!\|\dot\theta\|\,dt
 \le M \int_{L(T)}^{L(0)}\!\operatorname{dist}(s,\mathcal C)^{-q}\,ds .
$$

The integral is bounded by $C_{N,y,\tau}(1+L(0))$: each singularity has exponent $q<1$, and away from unit neighborhoods of the finite set the integrand is at most one. All bounds are independent of $T$. This proves finite total length and the displayed polynomial estimate. The circle mean follows from $|Y|\le\sqrt\tau\|\theta\|^2/(2\pi\sqrt m)$.

## Consequence for rare initializations

For fixed $N$, Gaussian i.i.d. or mirrored input parameters have polynomial moments of every fixed order in $m$. Thus $\mathbb E\sup_t |Y(t)|^2\le C_N(1+m)^{k_N}$. If a tracking proof gives an event $G_m$ with superpolynomially small failure probability, Cauchy–Schwarz gives

$$
 \sqrt m\,\mathbb E[|Y(\infty)|\,1_{G_m^c}]
 \le\sqrt{m\,\mathbb E\sup_t|Y(t)|^2\,\mathbb P(G_m^c)}=o(1).
$$

The same conclusion holds with an extra fixed power of the initial outputs, using higher Gaussian moments. A bad-event probability with a sufficiently large polynomial decay exponent also suffices. This removes one rare-event obstruction to a fixed-grid expectation theorem. The boundary-layer expansion on $G_m$, its error, and estimates uniform in growing $N$ require separate arguments.

**Other piecewise-linear flows.** For LeakyReLU, replace the indicator on inactive nodes in $B_g$ by the negative-side slope. Zero-projection rows disappear on the tangent space regardless of slope choice. For training with gates frozen, keep one fixed matrix per initial gate mask and take the tangent space to be the full hidden plane throughout. The balance, compression, gradient bounds and polynomial family then apply verbatim. Either a frozen-gate or a live-ReLU population mean is bounded by $C\|\theta\|^2/\sqrt m$. The argument uses finite piecewise-bilinear training data dependence. An extension to general smooth activations would need a different reduction.
