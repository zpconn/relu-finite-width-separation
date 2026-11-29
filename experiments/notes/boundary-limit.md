# From a mirrored ReLU network to its one-face correction

This argument concerns the ratio of a fixed training horizon to the width, as well as the initialization law. We give the fixed-grid reduction at logarithmically increasing horizons. The measurements at a fixed finite horizon and the expectation of an infinite-time endpoint require separate statements. Throughout, training gates on a face are the measurable coefficients of the chosen Clarke velocity, used consistently in both copies of the chain rule within a single network.

## Normalization and the coefficient

Let $L=m/2$, $\epsilon=m^{-1/2}$, $r=f|_{\rm grid}-y$, and write $A=JJ^\top/N$, $q=J_QJ^\top/N$, including the hidden rate in the Jacobian inner product. A superscript $*$ denotes the population value at initialization. Put $p=b\mathbf1^\top/N$, so $q^*=pA^*$. All grids below are fixed, odd, and at least three. Every $A^*$ is positive definite for ReLU and positive hidden rate. Indeed, a vector annihilating every hidden tangent feature would satisfy $\sum_l v_l g_l x_l=0$ on each open angular sector. Subtract across the boundary of node $i$. Only its gate changes, so $v_ix_i=0$.

Set $r^*(t)=-e^{-A^*t}y$. At one of the two orientations of a hidden vector perpendicular to $x_i$, let $g_l^0$ denote its gates at $l\ne i$, and put
$$
s=-r_i^*/N,\qquad u=-\sum_{l\ne i}g_l^0(x_i\cdot x_l)r_l^*/N .
$$
For normalized boundary coordinate $z$ let $z_\pm(0)=z$ and $\dot z_\pm=\pm(u+s g_\pm)$ with $g_\pm\in\partial[z_\pm]_+$. Write $g_0=\mathbf1_{z>0}$ and $D_k(t)=\int (g_+^k+g_-^k-2g_0)\,dz$ for $k=1,2$. The single-copy coefficient in units of $N^2$ is
$$
C_{\tau,N}=\frac{bN\tau^2}{\pi}\sum_i \operatorname{avg}_{\phi}\int_0^\infty
       [(s/2-u)D_1-sD_2]dt .
$$
The mirrored shortfall coefficient is $C_{2,N}-C_{1/2,N}$. The large-grid analysis uses $L_{\tau,N}=C_{\tau,N}/N$. The two orientations each have weight $1/2$. The constant $1/\pi$ equals $\varphi(0)\mathbb E|a|^3/2$ for independent standard normal readout and normal projection. The factor $1/2$ averages the two readout branches.

There is a version free of squared, possibly discontinuous gate observables. At terminal time $T$ the time integral in the preceding display equals
$$
\int_{\mathbb R}\left[(2g_0-1)\int_0^T(u+s g_0)dt-
               \frac{|z_+(T)|-|z_-(T)|}{2}\right]dz .
$$
Indeed, $s(g_++g_--2g_0)=\dot z_+-\dot z_--2(u+s g_0)$ and $g_\pm\dot z_\pm=d[z_\pm]_+/dt$ almost everywhere. This chain rule holds on sticking intervals. Combining the two identities gives the formula. The integrand vanishes outside the maximum integrated travel distance. In particular one can integrate the flux without assuming strong convergence of numerical or microscopic squared gates. [Independent coefficient calculations](kink_projection.md)

## Localization and time control

Fix $N,\tau,y$. All constants in this argument may depend on them. The independent objects are the $L$ triples $(a,w)$ before mirroring. Write $R=|a|+\|w\|$. Up to accumulated residual $\int\|r\|dt\le B$, the parameter equations and Gronwall's inequality give
$$
\|(a(t),w(t))-(a(0),w(0))\|\le C_B\epsilon R
$$
for either member. A gate can leave its original value only in a tube $E_i=\{|w\cdot x_i|\le C_B\epsilon R\}$. For each fixed moment order $k$, $\mathbb E[R^k\mathbf1_{E_i}]=O(\epsilon)$ and $\mathbb E[R^k\mathbf1_{E_i\cap E_l}]=O_N(\epsilon^2)$ for $i\ne l$. For the first bound, condition on the tangential coordinate and $a$ and absorb the normal coordinate on the right. For the second, the two normal coordinates determine $w$ by a fixed invertible matrix. The event requires $\|w\|\le C_N\epsilon|a|$, and the two-dimensional Gaussian small-ball bound applies.

With failure probability $O_D(m^{-D})$ for each fixed $D$, the empirical average of $R^2\mathbf1_{\cup E_i}$ is at most $C\epsilon$, the empirical average of $R^2$ is bounded, and $\|A_0-A^*\|\le m^{-1/4}$. These assertions follow by centering the independent pair contributions and expanding an even moment: every surviving distinct index occurs at least twice. For a tube variable its centered moment of order $k\ge2$ is $O_k(\epsilon)$. Thus the relative centered moment of order $2p$ is $O_p((L\epsilon)^{-p})$ when $L\epsilon\ge1$. Gaussian polynomial moments give the ordinary sample-mean bound for the other events. Take $p$ large enough for the desired $D$.

On this event, parameter motion within a fixed mask changes $A$ by $O(\epsilon)$ and the possible gate changes by $O(\epsilon)$ in operator norm. Choose $B>2\|y\|/\lambda_{\min}(A^*)+1$. While the accumulated residual stays below $B$, $A_t\succeq\lambda_{\min}(A^*)I/2$ for sufficiently large $m$. The identity $\dot r=-A_t r$ gives $\|r(t)\|\le\|y\|e^{-ct}$ with $c=\lambda_{\min}(A^*)/2$. Integrating rules out a first exit from the accumulated-residual bound. The event and conclusion are common to all measurable Clarke solutions. Global existence and measurable path selection for this piecewise polynomial training loss follow from the predecessor's construction in normalized coordinates; existence does not require interpolation. Equivalently, finite-time energy control precludes finite escape of local solutions. [Flow construction](https://github.com/zpconn/layer-rate-bias/blob/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895/formal/CircleFlowConstruction.lean) At times when a neuron stays at a node hyperplane, its normal derivative vanishes almost everywhere there, which gives the same output chain rule for every coefficient producing the selected velocity. At the hidden origin one may take a zero subgradient of the population norm on its zero set.

For subsequent bounded-time comparisons, Duhamel's formula gives $\sup_{[0,T]}\|r-r^*\|=O_p(\epsilon)$, since $\|A_0-A^*\|=O_p(\epsilon)$ and the dynamic perturbation is uniformly $O(\epsilon)$ on the localization event. The residual derivatives differ by the same order in essential supremum. These rates in probability need no $m$-independent probability-one bound on the rescaled initial kernel fluctuation.

## Subtracting static kernel disorder

On the localization event set $p_m=q_0 A_0^{-1}$ and $Z_m=p_m y$. Write $\delta$ for subtraction of the same finite network's initial value. Then
$$
Y(T)-Z_m=p_m r(T)-\int_0^T(\delta q-p_m\delta A)r\,dt .
$$
The expected static term on this event equals $py+O(1/m)$ up to a superpolynomially small omission. Expand $p_m-p=(q_0-pA_0)(A^*)^{-1}+(q_0-pA_0)[A_0^{-1}-(A^*)^{-1}]$. The first term has unconditional mean zero and finite moments. On the event the second has mean norm $O(1/m)$ by the bounded resolvent and Cauchy–Schwarz on the two empirical fluctuations. This calculation avoids defining the inverse on singular samples.

At bounded times replace $p_m$ by $p$ and $r$ by $r^*$ in the scaled drift integral. The error tends to zero in mean on the localization event. In fact $\delta A/\epsilon$ is bounded there. For $\delta q/\epsilon$ one can use a uniformly integrable upper bound, the empirical average of $C(R^2+R^3/\|w\|)$. Each summand has a moment of order $1+\eta$ for $0<\eta<1$. This follows from the exact population feature $\|w\|/\pi$ and its radial gradient. This domination also bounds the expected integral after time $T$ by $Ce^{-cT}$ uniformly in width.

## First-order terms that survive

On compact subsets of parameter space away from all initial faces and the radial origin, both branches keep their gates. Their first-order readout displacements coincide and their first-order hidden displacements have opposite signs. Indeed, insert the **common actual residual** in the force evaluated at the initial weights; replacing moving parameters in this force incurs a uniform $O(\epsilon^2)$ error after integration. The two first variations cancel in any smooth pair kernel atom invariant under changing the readout sign with the corresponding hidden displacement reversed. This applies to the readout Gram and both parts of the continuous population row. The hidden portion of the row for node $i$ equals $\tau a^2[w\cdot x_i]_+/(\pi\|w\|)$ before division by $N$. The integrable radial majorant above allows removal of the compact cutoff by dominated convergence. The readout-weight change in the hidden Gram is handled at fixed initial gates in exactly this manner. Mixed products of a changing gate and a changing readout weight contribute $O(\epsilon^2)$ in mean, by the tube moment bound.

It remains to replace binary initial gates with selected current gates at the initial squared readouts. Two-face tubes cost $O(\epsilon^2)$ in mean. In a single-face tube the only changed entries of its hidden Gram are $(i,i)$ with multiplier $g_i^2-g_0$ and $(i,l),(l,i)$ with multiplier $(x_i\cdot x_l)g_l^0(g_i-g_0)$. The active nodes excluding $i$ contain one member of each pair reflected across the line through $x_i$, so $\sum_{l\ne i}(x_i\cdot x_l)g_l^0=-1/2$. Applying $N^2p(\delta A)r^*$ to these entries gives the combination of $D_1$ and $D_2$ displayed above, including its sign.

## Justification of the scalar reduction on regular faces

Use the normal projection divided by $\epsilon\tau|a|$ as initial and evolving coordinate, with the **initial** readout magnitude in this normalization. On compact sets with $|a|$ and the tangential radius bounded above and away from zero, its differential equation has the two velocities $\pm(u+s g)$ up to an error tending uniformly to zero on bounded time intervals in probability. This follows directly from the parameter bound and residual comparison. The other training gates remain fixed. The coordinate paths are equi-Lipschitz there. Any uniform subsequential limit satisfies the scalar inclusion: take a weak-star convergent subsequence of the bounded selected gates, use the unique gate off zero, and its convex interval at zero.

For the target $1+\cos u$, both one-sided velocities are linear combinations of two decaying exponentials. Each changes sign at most once unless identically zero. If they have no common zero, the limiting scalar trajectory is unique for almost every initial coordinate. On intervals with two positive or two negative velocities, the travel times follow by integrating to the first crossing and then integrating the other velocity. On an attracting interval the first hit is followed by sticking, and on a repelling interval a trajectory initially off the surface travels away. An attracting interval that ends at a simple sign switch releases its collapsed mass into the side with the common direction of travel. Before a subsequent repelling interval this mass has already moved a strictly positive distance into that side. The only isolated problematic initial locations are threshold trajectories arriving at the instant a velocity vanishes. At a face with one velocity identically zero and the other of constant sign, crossing into the stationary side gives absorption; the backwards departure ambiguity from an initial point exactly at zero has zero initial measure. The constant target has two opposite velocities of fixed signs.

The compactness argument then gives convergence of the endpoints for every convergent sequence of regular initial coordinates, including changes in $a$ and tangential coordinate inside the cutoff. The integrated projection converges even if gate indicators do not converge pointwise: the endpoint chain-rule formula still holds up to a uniformly vanishing error when the two velocity equations have uniformly vanishing additive errors. It is essential to apply the chain rule *before* passing to the limit of the squared gates.

For clarity, the normalization of the empirical tube measure is $1/(L\epsilon)$. Against each bounded continuous compactly supported test function of $(w\cdot x_i/\epsilon,a,w\cdot x_i^\perp)$ it converges in probability to Lebesgue measure in the first coordinate times $\varphi(0)$ and independent Gaussian laws in the last two. Change variables in its expectation and bound its variance by $O((L\epsilon)^{-1})$. Compact exhaustion and a countable dense test family yield vague convergence in probability. The preceding sequential endpoint convergence allows integration of the actual sample-dependent characteristics against this random measure: along any almost surely converging subsequence apply weak convergence on a compact cutoff, excluding arbitrarily small open neighborhoods of the finitely many exceptional normal thresholds. Moving thresholds under nonzero $a$ are obtained by the continuous scale change $z\mapsto\tau|a|z$. Tube moment bounds give vanishing cutoff error in $L^1$, first for large radii or readouts, then for small $|a|$ or tangential radius, by conditioning the normal Gaussian on the two other coordinates. Thus the integral converges in mean. Changing the normal variable by $\tau|a|$ accounts for its third power of the readout magnitude after kernel weighting.

## Precise scope

For the nonresonant faces this proves convergence of the expected single-copy shortfall in root-width units to the indicated coefficient at any $T_m$ with $\sqrt m\,e^{-cT_m}\to0$ and $T_m$ bounded by a fixed polynomial in $m$. On the exceptional localization event use the exact energy identity
$$
\frac{d}{dt}\sum_j(a_j^2+\|w_j\|^2/\tau)=-4Q_N[(f-y)f]\le Q_N y^2 .
$$
The population mean is bounded by this energy times $\sqrt\tau/(2\pi\sqrt m)$. Together with arbitrarily high powers in the exceptional probability this removes its contribution at these horizons. The same coefficient describes the infinite-time endpoint *restricted to the localization event*, by exponential residual decay there. These statements are for fixed $N$. The endpoint extension below handles rare seeds at fixed grid size. Uniformity in growing grids needs separate estimates.

The only common-zero resonance for the two rates of the paired contrast is described separately below. For $N\ge5$ the cosine coefficient of $u+s/2$ has a nonzero factor proportional to $\cos(2\pi i/N)\pm N^{-1}\tan(\pi/N)\sin(2\pi i/N)$. Its first summand has magnitude at least $\sin(\pi/(2N))>\tan(\pi/N)/N$. Hence $s,u$ cannot vanish together at finite time. For $N=3$ the tangential ambient term can vanish identically on a reflected pair of faces. When $s$ changes sign, the reduced inclusion alone admits delayed departures. The numerical coefficients for immediate and delayed release are distinguishable in exact arithmetic. Applying the nonresonant uniqueness argument to such a face would be invalid. [Microscopic transport](boundary_transport.md)

## Unfolding the three-node resonance

Here $r=f-y$. At $N=3$ the two reflected grid nodes $i,l$ with label $1/2$ have the same deterministic residual
$$
R(t)=-e^{-\lambda_0 t}+\tfrac12 e^{-\lambda_1t}.
$$
At the slower hidden rate it increases through a simple zero $t_*$; at the faster rate there is no zero at positive time. On each resonant oriented face only node $l$ contributes to the ambient normal drive. Up to the same signed positive scale and sign convention, the true one-sided velocities are proportional to $r_l$ and $r_l-2r_i$. Their zero times are therefore the zeros of $r_l$ and $2r_i-r_l$. We justify the immediate-release convention in the limiting coefficient by first analyzing the approach to $t_*$ and then the crossing of the two zero times.

Write $v=e_i-e_l$. Up to and including $t_*$ the scalar limit has unique paths for almost every initial normal coordinate, including the terminal position of every captured interval. In Duhamel's formula for $(r_m-r^*)(t_*)/\epsilon$, the integrand can be expanded on the localization event as
$$
-e^{-A^*(t_*-t)}
\left[\frac{A_0-A^*}{\epsilon}+\frac{A_t-A_0}{\epsilon}\right]r^*(t)+o_p(1)
$$
in integrated norm. The product error is $O_p(\epsilon)$ by the uniform bounded-time residual and matrix comparisons. The integrated dynamic part has a deterministic vector limit. To check this stronger statement, apply an arbitrary smooth row test to the Duhamel integrand. On each marked face the other rows involve $s(g_\pm-g_0)$, and the marked row involves $g_\pm(u+s g_\pm)-g_0(u+s g_0)$. The first expression is the signed difference of the characteristic velocity from the fixed-mask velocity. The second is the signed derivative of the positive part minus its fixed-mask counterpart. Integration by parts transfers any smooth time weight to the coordinate paths; all error bounds use only bounded variation of that test and the uniform velocity errors on the compact cutoff. The same tube measure argument therefore applies to the entire vector with the smooth matrix weight $e^{-A^*(t_*-t)}$. Reflection interchanging $i,l$ preserves the deterministic initial law, target and scalar solutions through $t_*$. Thus $v$ annihilates this deterministic vector.

The remaining random term is a sum of independent *initial* pair contributions. By the scalar central limit theorem,
$$
\epsilon^{-1}v^\top r_m(t_*)\ \Longrightarrow\ \mathcal N(0,V),\qquad V>0.
$$
There is an inessential factor of two in $V$ since $L=m/2$. To see strict positivity, restrict one initial neuron to an open sector on which only node $i$ is active. Its train Gram there has only one nonzero entry, proportional to $[w\cdot x_i]^2+\tau a^2$. The coefficient of this nonconstant variable in the projected integral is proportional to $\int_0^{t_*}e^{-\lambda_1(t_*-t)}R(t)dt$, which is strictly negative. The centering term is constant across the draws. The i.i.d. summands have finite variance. The argument up to $t_*$ applies to any sequence of measurable finite-network selections; its residual remainder tends to zero in probability uniformly in this sequential sense.

On a sufficiently small fixed neighborhood of $t_*$, $r_l$ and $2r_i-r_l$ are both strictly monotone with probability tending to one: their a.e. derivatives are uniformly $O_p(\epsilon)$ from $R'$, bounded away from zero there. Their roots differ from $t_*$ by $O_p(\epsilon)$. The change of $r_i-r_l$ between either root and $t_*$ is $O_p(\epsilon^2)$, because its derivative is uniformly $O_p(\epsilon)$. By the nondegenerate continuous limit above, an $O_p(\epsilon^2)$ perturbation cannot make $r_i-r_l$ vanish at the first root with probability bounded away from zero. The roots are distinct with probability tending to one. This normal fluctuation can be shared by both resonant orientations. Independence of orientations is unnecessary.

Each initially trapped branch now sees attraction, a nonempty interval on which the two velocities have the same strict sign, and repulsion. Its normal displacement across the middle interval can be very small, but has a strict sign by the **exact finite-network** velocity law. Once repelling, it stays on that side until any fixed later time: the finite-network residuals have the limiting strict signs on compact intervals away from the root, and the sign of the readout stays fixed on the compact marked set. The absolute value of the limiting endpoint is independent of which side received the mass, since the limiting post-switch velocities have equal magnitude and opposite signs at these faces. This proves convergence of the projected endpoint functional even though a trajectory remaining on the repelling face would also solve the isolated scalar inclusion. The initialization thresholds at the ends of a trapped interval have zero measure. Trajectories in its interior are captured before any fixed time sufficiently close to $t_*$ by inward velocities bounded away from zero on a preceding compact interval. This follows by uniform path convergence followed by the exact signed one-sided speed bound. Trajectories off the trapped slab have the ordinary continuity argument. Arbitrarily small initial readouts, tangential radii and multi-face tubes are removed by the preceding moment estimates.

## Infinite-time extension for ReLU

For fixed $N$, the polynomial path-length bound for the ReLU flow yields existence of each endpoint and a polynomial majorant in $m$ and the initial parameter norm, uniform in the chosen solution. This is a global estimate independent of the empirical kernel inverse. By Cauchy–Schwarz, Gaussian moments of that polynomial and the exceptional set bound $O_D(m^{-D})$ for arbitrarily large $D$, the omitted endpoint contributes $o(m^{-1/2})$ in expectation. On the localization event the exponential drift bound permits taking the terminal time to infinity. Combining the regular and resonant cases therefore gives the fixed-$N$ mirrored limit
$$
\lim_{m\to\infty}\sqrt m\,[c_N-N^2\mathbb E(Y_{1/2}-Y_2)]
   = C_{2,N}-C_{1/2,N}
$$
for $y=1+\cos u$ and every sequence of measurable Clarke selections. The length estimate uses increasing constants with $N$ and cannot supply a bound uniform in growing grids. [Endpoint integrability argument](endpoint_integrability.md) · [All-grid positivity and large-grid analysis](large_n.md)
