# Proofs of Theorems 2 and 3: Moving ReLU gates

Throughout this section fix an odd integer $N\ge3$, target $y_i=1+\beta\cos(2\pi i/N)$ with $\beta\in\{0,1\}$, hidden rate $\tau\in\{1/2,2\}$, total physical width $m=2L$, and $\epsilon=m^{-1/2}$. For any measurable global Clarke selection, there exists a jointly measurable representative of the admissible gates $g_{i,k}(t)\in\partial[w_k(t)\cdot x_i]_+$ appearing in both Jacobians of the empirical Gram $A_t$ and angular row $q_t$, so $\dot r=-A_t r$ and $\dot Y=-q_t r$ hold almost everywhere. Write $\lambda_{0,N},\lambda_{1,N}$ for the constant and first-cosine eigenvalues of $A^*$, $r^*(t)=-e^{-tA^*}y$, $b_{\tau,N}=(2+\tau)/(\pi^2\lambda_{0,N})$, and $p=b_{\tau,N}\mathbf 1^\top/N$, so that $q^*=pA^*$ and $py=b_{\tau,N}$.

## Localization, centering, and single-face reduction

::: {#lem-relu-tracking .lemma title="High-probability localization, residual tracking, and static centering"}
Set $R_j=(a_j^2+\|w_j\|_2^2)^{1/2}$ and define the initial near-face strip $E_i=\{|w\cdot x_i|\le C_N\epsilon R\}$. There exists a contraction rate $\gamma_N>0$ common to both copies such that for every fixed $D>0$ and sufficiently large $L$, there is a measurable localization event $\Omega_L$ with $\Pr(\Omega_L^c)=O_D(m^{-D})$ on which, for every measurable global Clarke selection:

1. $\|A_t-A_0\|\le C_N\epsilon$, $\|r(t)\|_N\le\|y\|_N e^{-\gamma_N t}$, and every neuron displacement is at most $C_N\epsilon R_j$ for all $t\ge0$ (hence a gate at $x_i$ can change only for draws in $E_i$);
2. with $O(\epsilon)$ initial Gram tolerance at fixed confidence, $\|r-r^*\|_\infty+\|\dot r-\dot r^*\|_{L^\infty}=O_p(\epsilon)$;
3. setting $p_m=q_0 A_0^{-1}$, $Z_m=p_m y$, $\delta q_t=q_t-q_0$, and $\delta A_t=A_t-A_0$, one has on $\Omega_L$
$$
Y(T)-Z_m=p_m r(T)-\int_0^T(\delta q_t-p_m\delta A_t)r(t)\,dt,
\quad \big|\mathbb E[(Z_m-py)\mathbf 1_{\Omega_L}]\big|=O_N(1/m).
$$
[Localization and residual tracking](../formal/ReLUUniformTracking.lean#L46-L103) · [Static centering](../formal/ReLUStaticCentering.lean#L80-L126)
:::

::: {.proof}
Because $N$ is odd, distinct grid nodes have distinct boundary lines $w\cdot x_i=0$; crossing one boundary jumps a linear combination of hidden tangent features by its $i$th coefficient times $x_i$, forcing the population Gram $A^*$ to have a strict spectral gap $\gamma_N>0$. For a standard 3D Gaussian $(a,w)$, direction is uniform and independent of $R$, so $\mathbb E[R^{2k}\mathbf 1_{|w\cdot x_i|\le\rho R}]=\rho\,\mathbb E[R^{2k}]$ for $0\le\rho\le1$. Concentration of the $L$ independent pair draws controls total sample energy, strip energy in every $E_i$, and initial Gram error (to tolerance $O(m^{-1/4})$) outside an event of probability $O_D(m^{-D})$. While $\int_0^t\|r\|_N\,ds$ remains bounded, Gronwall's inequality bounds each neuron's displacement by $C_N\epsilon R_j$, confining gate switches to $E_i$ and perturbing $A_t$ from $A_0$ by at most $C_N\epsilon$. This preserves the spectral gap of $A_t$ for all $t\ge0$ and gives $\|r(t)\|_N\le\|y\|_N e^{-\gamma_N t}$, closing the bootstrap and proving (1) and (2).

Integrating $\dot Y-p_m\dot r=-(\delta q_t-p_m\delta A_t)r(t)$ from $0$ to $T$ yields the identity in (3). Expanding $p_m-p=(q_0-pA_0)(A^*)^{-1}+(q_0-pA_0)(A_0^{-1}-(A^*)^{-1})$, the linear term has exact mean zero because $q^*=pA^*$, while on $\Omega_L$ the empirical inverse is bounded and both $q_0-q^*$ and $A_0-A^*$ have $L^2$ norm $O(m^{-1/2})$. Hence $\mathbb E[(Z_m-py)\mathbf 1_{\Omega_L}]=O_N(1/m)$.
:::

::: {#lem-relu-bulk .lemma title="Bulk cancellation, angular-row vanishing, and single-face reduction"}
Fix $T\ge0$. On $\Omega_L$, replacing $(p_m,r)$ by $(p,r^*)$ in $\int_0^T(\delta q_t-p_m\delta A_t)r(t)\,dt$ changes the restricted expectation by $o(\epsilon)$. Moreover:

1. the moving angular-row contribution satisfies $\mathbb E\big[\big|\int_0^T\delta q_t r^*(t)\,dt\big|\mathbf 1_{\Omega_L}\big]=o(\epsilon)$;
2. pairs starting in two distinct strips $E_i\cap E_l$ ($i\ne l$) have weighted mass $O_N(\epsilon^2)$, and off-strip pairs plus readout-squared variations in the hidden Gram contribute $o(\epsilon)$ in restricted mean.

Consequently, up to $o(\epsilon)$ in restricted mean on $[0,T]$, the drift integral reduces to single-face changes of the hidden-layer gate in $\delta A_t$ multiplied by initial squared readouts. [Two-face estimate](../formal/ReLUBulkExpectation.lean#L85-L134) · [Angular-row cancellation](../formal/ReLURadialMean.lean#L74-L231)
:::

::: {.proof}
Because $Q[a_j(w_j\cdot x)_+]=a_j\|w_j\|_2/\pi$ has hidden derivative proportional to $w_j/\|w_j\|_2$, the scaled increment $\delta q_t/\epsilon$ is dominated by the empirical average of $C_N(R^2+R^3/\|w\|_2)$ over initial pairs. Since the planar Gaussian radial density vanishes linearly at $\|w\|_2=0$, $R^3/\|w\|_2$ has uniformly bounded $L^{p'}$ moments for every $1\le p'<2$, controlling both small hidden radii and large initial parameters. Away from the strips and origin, mirrored parity cancels all first-order terms in the readout Gram, fixed-gate hidden Gram, and angular row; across a marked face the numerator $\tau a^2[w\cdot x_i]_+/(\pi\|w\|_2)$ vanishes on the face and is controlled by the radial majorant, giving (1). Finally, two distinct normals $x_i,x_l$ span $\mathbb R^2$, so $E_i\cap E_l$ forces $\|w\|_2\le C_N\epsilon|a|$, giving mass $O_N(\epsilon^2)$, while multiplying a changed gate by $\Delta(a^2)$ costs one factor of $\epsilon$ from displacement and another from the strip, proving (2).
:::

::: {#lem-normal-primitive .lemma title="Scalar normal reduction and time-integrated gate-modulus identity"}
Fix a training face $w\cdot x_i=0$ with either tangential orientation, drives $u,s$ as in Definition 2.3, and rescaled normal coordinate $z=(w\cdot x_i)/(\epsilon\tau|a|)$.

1. For any admissible two-branch scalar characteristic pair $(X_+,X_-)$ with gates $(g_+,g_-)$ starting at $z$ and $h=\mathbf 1_{\{z>0\}}$, one has the exact identity
$$
\begin{aligned}
\int_0^T\Big[\big(\tfrac{s}{2}-u\big)(g_++g_--2h)-s(g_+^2+g_-^2-2h)\Big]\,dt
&=(2h-1)\int_0^T(u+s h)\,dt \\
&\quad-\tfrac12\big(|X_+(T)|-|X_-(T)|\big).
\end{aligned}
$$
2. On every nonresonant face (every face except the resonant slow three-node mixed face), for almost every fixed initial mark, the physical normal trajectories converge uniformly to $(X_+,X_-)$ on $[0,T]$ along $\Omega_L$, and their terminal moduli $|X_\pm(T)|$ agree with the deterministic scalar face history. [Time-integrated gate identity](../formal/ReLUCanonicalPrimitive.lean#L96-L133)
:::

::: {.proof}
Because $g_\pm\dot X_\pm=\frac{d}{dt}[X_\pm]_+$ almost everywhere, $\dot X_\pm=\pm(u+sg_\pm)$, and $|X|=2[X]_+-X$, eliminating $g_\pm^2$ via $sg_\pm^2=\pm g_\pm\dot X_\pm-ug_\pm$ and integrating from $0$ to $T$ produces (1) directly (with the diagonal and off-diagonal hidden-Gram contractions matching $(s/2-u)D_1-sD_2$ because the active neighboring projections onto $x_i$ sum to $-1/2$ by polygon reflection).

On $[0,T]$, the one-sided velocities $u$ and $u+s$ are linear combinations of $e^{-\lambda_{0,N}t}$ and $e^{-\lambda_{1,N}t}$, each changing sign at most once, partitioning $[0,T]$ into at most three intervals of fixed sign configuration. On through-flow, inward (capturing), and outward intervals, direct integration of the one-sided bounds yields stability of crossing times, capture, and side retention under uniform $o(1)$ velocity errors for every label outside the null set of grazing labels that hit zero exactly at a sign reversal. This proves (2) on all nonresonant faces.
:::

## Resonant three-node release and infinite-time endpoint limit

::: {#prop-n3-release .proposition title="Erlang small-ball anticoncentration and physical root separation on three nodes"}
Consider the mixed target on $N=3$ at the slow rate $\tau=1/2$, where $a_0=\lambda_{0,3}>a_1=\lambda_{1,3}$, the two reflected nodes $i,l\in\{1,2\}$ share population residual $R_*(t)=-e^{-a_0t}+e^{-a_1t}/2$, and $R_*$ has a simple zero at $t_*=\log(2)/(a_0-a_1)$. Set $v=e_1-e_2$.

1. Decomposing $v^\top r(t_*)/\epsilon=\Xi_L+E_L$, where $\Xi_L$ is the static initial-Gram fluctuation tested against $e^{-a_1(t_*-t)}v$ and $r^*(t)$, one has $E_L\to0$ in probability for every measurable selection, and
$$
\Pr(|\Xi_L|\le\delta)\le C\delta+2e^{-L/288}\qquad(\forall\,\delta>0).
$$
2. There exists a single measurable event of probability tending to $1$ on which the physical residuals $r_1,r_2$ are strictly increasing near $t_*$ and have distinct roots within $O_p(\epsilon)$ of $t_*$. Consequently, for almost every label in the trapped interval, the captured negative-readout branch exits immediately between the two roots and has unique limiting modulus $|X_-(T)|=\int_{t_*}^T R_*(t)\,dt/6$ for all $T>t_*$, independent of the exit side. [Conditional small-ball bound](../formal/ReLUResonanceProbability.lean#L93-L176) · [Physical root separation](../formal/ReLUThreeFluctuation.lean#L23-L42) · [Outgoing modulus](../formal/ReLUTrappedModulus.lean#L55-L90)
:::

::: {.proof}
In $E_L$, the moving-Gram term tested against the smooth weight $e^{-a_1(t_*-t)}v$ reduces on each branch to changes in position and positive part of position; integrating by parts transfers the derivative to the smooth weight without dividing by $s$, and reflection exchanging nodes $1$ and $2$ preserves the Gaussian layer limit while reversing $v$, forcing $E_L\to0$ in probability.

For $\Xi_L$, consider the hidden-weight sector where node $1$ is the unique active node (Gaussian angular mass $1/6$). Outside an event of probability at most $2e^{-L/288}$, at least $L/12$ draws fall in this sector. Conditioning on all hidden weights and on readouts outside an even subset of size $\asymp L$ in this sector, each remaining readout square enters $\Xi_L$ with common nonzero coefficient proportional to $-\frac{\tau}{3L\epsilon}\int_0^{t_*}e^{-a_1(t_*-t)}R_*(t)\,dt>0$ of order $L^{-1/2}$. Because the sum of two independent standard normal squares is $\mathrm{Exp}(1/2)$, pairing these readouts produces an Erlang sum with conditional density $O(L^{-1/2})$, so the scaled sum has bounded conditional density $O(1)$. Averaging yields $\Pr(|\Xi_L|\le\delta)\le C\delta+2e^{-L/288}$, proving (1).

By Lemma 5.1(2), both exact residuals are strictly increasing on a neighborhood of $t_*$ with probability tending to $1$, each possessing a unique root within $O_p(\epsilon)$ of $t_*$. Coincident roots force $(r_1-r_2)(t_*)/\epsilon$ into a shrinking interval because $\frac{d}{dt}(r_1-r_2)=O_p(\epsilon)$ near $t_*$; by (1), this occurs with vanishing probability. For any label strictly inside the initial trapped interval, the physical branch hits zero before the first root; between the two distinct roots both one-sided fields share the same strict sign, pushing the particle off the face before the second root, after which the outward field carries it monotonically with limiting modulus $\int_{t_*}^T R_*(t)\,dt/6$ regardless of exit side.
:::

::: {#prop-endpoint-limit .proposition title="Gaussian layer limit and passage to the infinite-time endpoint"}
For every odd $N\ge3$, target $y_i=1+\beta\cos u_i$ ($\beta\in\{0,1\}$), and every sequence of measurable selections of global Clarke flows,
$$
\lim_{L\to\infty}\sqrt{2L}\,S_{2L}(\infty)=C_{2,N}-C_{1/2,N}=\kappa_{\rm mir}^h(N),
$$
where $C_{\tau,N}$ is the face integral of Definition 2.3. [Measured node limit](../formal/ReLUNodeLimit.lean#L40-L55) · [Unconditional endpoint law](../formal/HeadlineReLUComplete.lean#L19-L64)
:::

::: {.proof}
Fix a finite horizon $T\ge0$. At each face, introduce coordinates $(a,b_0,v_0)$ with tangential coordinate $b_0$ and rescaled normal coordinate $v_0=(w\cdot x_i)/\epsilon$, so the empirical measure has density $\varphi(\epsilon v_0)\,dv_0$ times standard Gaussian laws in $(a,b_0)$. On compact regions, $\varphi(\epsilon v_0)\to\varphi(0)$, Lemmas 5.1–5.3 and Proposition 5.4 identify the score limit for almost every mark (uniformly over retained draws), and Cauchy–Schwarz absorbs the vanishing excluded-root event. In the tails, strip membership forces $|v_0|\le C_N(1+|a|+|b_0|)$ while the score is bounded by $C_{N,T}(1+|a|+|b_0|)^2$, leaving a finite Gaussian third-moment majorant. Changing variables $v_0=\tau|a|z$ with pair weight $\tau a^2/2$ and using $\varphi(0)\mathbb E|a|^3/2=1/\pi$ produces the prefactor $\tau^2/(2\pi)$ per orientation, so the scaled finite-horizon drift converges to the $T$-truncated version of $C_{2,N}-C_{1/2,N}$.

To remove the horizon $T$, note that on $\Omega_L$ exponential residual decay $\|r(t)\|_N\le\|y\|_N e^{-\gamma_N t}$ and the radial majorant bound the tail beyond $T$ by $C_N e^{-\gamma_N T}$ uniformly in $L$. On $\Omega_L^c$, Proposition 4.4(1) yields an all-seed $L^2$ contrast bound of $O(L^{38})$; choosing $D=80$ in Lemma 5.1 makes $\sqrt{2L}\,\mathbb E[|D_{2L}(\infty)-c_N(\infty)|\mathbf 1_{\Omega_L^c}]\le C L^{38.5-40}\to0$. Letting $L\to\infty$ first and then $T\to\infty$ gives $\sqrt{2L}\,S_{2L}(\infty)\to C_{2,N}-C_{1/2,N}$.
:::

## Evaluation of the two targets and large-grid limits

::: {#prop-const-target .proposition title="Constant-target pure sliding, exact formula, and large-grid limit"}
For the constant target $y_j=1$ on any odd $N\ge3$ and either rate $\tau\in\{1/2,2\}$ with $a=\lambda_{0,N}(\tau)$ and $Q_N^{\rm clock}(t)=(1-e^{-at})/(Na)$:

1. Admissible scalar characteristic pairs exist, and for every admissible pair one has for almost every $t>0$:
$$
D_1(t)=0,\qquad D_2(t)=-\frac{Q_N^{\rm clock}(t)}{4}=-\frac{1-e^{-at}}{4Na}<0.
$$
2. The single-rate coefficient equals
$$
C_{\tau,N}=\frac{\tau^2 b_{\tau,N}}{8\pi a^2}=\frac{\tau^2 k_0(\tau)}{8\pi a^3},
\qquad k_0(\tau)=\frac{2+\tau}{\pi^2},
$$
and the paired coefficient satisfies $\kappa_{\rm mir}^{\rm const}(N)=C_{2,N}-C_{1/2,N}>0$ for every odd $N\ge3$.
3. As $N\to\infty$, $\kappa_{\rm mir}^{\rm const}(N)\to\frac{21\pi^3}{800}\in(0.81391476285786,0.81391476285788)$ and $\kappa_{\rm mir}^{\rm const}(N)/N\to0$. [Physical face sum](../formal/KappaConstLimit.lean#L245-L264) · [Discrete rate comparison](../formal/KappaPositive.lean#L135-L147) · [Constant-target limits](../formal/KappaConstLimit.lean#L316-L330)
:::

::: {.proof}
For $y\equiv1$, every node has residual $r_i^*(t)=-e^{-at}$, so $s(t)=e^{-at}/N$ and $u(t)=-s(t)/2$. In the sliding clock $q=Q_N^{\rm clock}(t)=\int_0^t s(v)\,dv$, the inward branch has speeds $+1/2$ on $\{z<0\}$ and $-1/2$ on $\{z>0\}$, capturing precisely $[-q/2,q/2]$ by clock time $q$ with sliding gate $g_-=1/2$ (the unique value giving $-s/2+sg_-=0$), while the outward branch preserves its initial binary gate almost everywhere. On $[-q/2,0]$ the linear gate jumps by $+1/2$ and on $(0,q/2]$ by $-1/2$, so $D_1(t)=0$; the squared gate jumps by $+1/4$ and $-3/4$, giving $D_2(t)=-q/4<0$ almost everywhere and proving (1).

Integrating $-s(t)D_2(t)=s(t)Q_N^{\rm clock}(t)/4$ over $(0,\infty)$ gives $(Q_N^{\rm clock}(\infty))^2/8=1/(8N^2a^2)$ per oriented face. Summing over $2N$ oriented faces and multiplying by $N b_{\tau,N}\tau^2/(2\pi)$ gives $C_{\tau,N}=\tau^2 k_0(\tau)/(8\pi a^3)$. Bounding the even-frequency alias series of Proposition 3.1 gives $\lambda_{0,N}(2)\le\frac52\lambda_{0,N}(1/2)$; since $\tau^2 k_0(\tau)$ grows by $128/5>(5/2)^3$ between $\tau=1/2$ and $\tau=2$, we get $\kappa_{\rm mir}^{\rm const}(N)>0$ for every odd $N\ge3$, proving (2). As $N\to\infty$, $a\to k_0(\tau)$, so $C_{2,N}\to\pi^3/32$ and $C_{1/2,N}\to\pi^3/200$, whose difference is $21\pi^3/800$, giving (3).
:::

::: {#prop-mixed-target .proposition title="Mixed-target face geometry, strict positivity, and continuum limit"}
For the mixed target $y_j=1+\cos u_j$:

1. On every odd grid $N\ge3$, $\kappa_{\rm mir}^{\rm mix}(N)>0$.
2. Along odd integers $N\to\infty$,
$$
\frac{\kappa_{\rm mir}^{\rm mix}(N)}{N}\longrightarrow L_{\rm mix}
=\frac{128}{96+9\pi^2}-\frac{32}{120+9\pi^2}
\;\in\;(0.53930430860,\,0.53930430862).
$$
[Half-polygon sums](../formal/FaceGeometry.lean#L29-L66) · [Regular value and travel bound](../formal/KappaLargeGrid.lean#L208-L214) · [Weighted face error](../formal/KappaFaceBounds.lean#L84-L142) · [Signed grid sum](../formal/GridMixedSign.lean#L70-L88) · [Finite-grid margin](../formal/FiniteKappaRange.lean#L76-L78) · [Three-node transport](../formal/N3KappaTransport.lean#L30-L32) · [Five-node sign](../formal/N5KappaPositive.lean#L156-L167) · [Finite-grid error](../formal/KappaGridLimit.lean#L84-L97) · [Certified enclosure](../formal/KappaPositive.lean#L102-L117)
:::

::: {.proof}
Write $c_i=\cos u_i$, $a=\lambda_{0,N}(\tau)$, $b=\lambda_{1,N}(\tau)$, and $N s(t)=e^{-at}+c_i e^{-bt}$. Evaluating the exact active half-polygon trigonometric sums ($\sum\cos\theta=-1/2$, $\sum\cos^2\theta=(N-2)/4$, $\sum\sin\theta\cos\theta=\mp\tan(\pi/N)/4$) yields the centered velocity
$$
U_i(t)=u(t)+\tfrac12 s(t)=e^{-bt}C_i,
\qquad C_i=\tfrac14\big[c_i\pm N^{-1}\tan(\pi/N)\sin u_i\big],
$$
with one-sided velocities $U_i\pm s/2$. When $a\ge b$ and $M_i=\max(|c_i|,|1+c_i|)$, we have $N|s|\le M_i e^{-bt}$. Whenever $|C_i|>M_i/(2N)$, both branches cross at most once with binary gates ($D_1=D_2=-\mathrm{sgn}(C_i)\int_0^t s$), giving $N$ times the face integral as
$$
V_i=|C_i|\big(H_\tau+c_i J_\tau\big),\qquad H_\tau=\frac{1}{b(a+b)},\qquad J_\tau=\frac{1}{2b^2}.
$$
On faces where $|C_i|\le M_i/(2N)$, integrating the speed bound $(|C_i|+M_i/(2N))e^{-bt}$ bounds $|D_1|$ and $D_1-D_2$ (via $0\le g(1-g)\le1/4$) uniformly for every sliding history.

*Range $N\ge99$:* Set $A_N=4b_{2,N}H_2-b_{1/2,N}H_{1/2}/4$ and $B_N=4b_{2,N}J_2-b_{1/2,N}J_{1/2}/4$. Sampled-eigenvalue enclosures give $A_N\ge10$ and $0\le B_N\le12$, while the crossing and travel bounds place $4b_{2,N}V_i^{\rm fast}-b_{1/2,N}V_i^{\rm slow}/4$ within $[80(1-c_i^2)+7]/N$ of $|c_i|(A_N+B_N c_i)/4$. Summing over $i$ using $\sum c_i=0$ and $\sum c_i^2=N/2$ yields total error $\le 47$ per orientation, whereas $|c|(A_N+B_Nc)\ge10c^2+B_Nc-3$ gives leading sum $\ge N/2>47$, proving $\kappa_{\rm mir}^{\rm mix}(N)>0$ for all odd $N\ge99$.

*Range $3\le N\le97$:* For odd $7\le N\le97$, rational interval arithmetic encloses the discrete eigenvalues and oriented speeds at every node, certifying $\kappa_{\rm mir}^{\rm mix}(N)/N>0.11684$. For $N=3$, integrating the fast oblique crossing on $[0,5]$ and the two slow inward faces on $[0,20]$ with exponentially decaying tails (covering either exit side of the resonant face) proves $\kappa_{\rm mir}^{\rm mix}(3)>0$ (numerical quadrature yields $1.304715$). For $N=5$, integrating the two weak fast inward faces on $[0,12]$ and summing with the remaining faces proves $\kappa_{\rm mir}^{\rm mix}(5)>0$. This completes (1).

*Continuum limit:* Dividing the two oriented sums by $2\pi N$ places $\kappa_{\rm mir}^{\rm mix}(N)/N$ within $47/(\pi N)$ of $\frac{1}{4\pi N}\sum_i|c_i|(A_N+B_Nc_i)$. As $N\to\infty$, $N^{-1}\sum_i|c_i|\to 2/\pi$, $N^{-1}\sum_i|c_i|c_i\to0$, $b_{\tau,N}\to1$, $a\to(2+\tau)/\pi^2$, and $b\to(1+\tau)/8$ (Proposition 3.1). Each rate therefore contributes $\tau^2/[2\pi^2 b(a+b)]$, whose fast-minus-slow difference is
$$
L_{\rm mix}=\frac{128}{96+9\pi^2}-\frac{32}{120+9\pi^2}
\;\in\;(0.53930430860,\,0.53930430862),
$$
with the decimal enclosure certified from rational bounds on $\pi$.
:::

::: {.proof title="Proof of Theorem 2"}
Existence of measurable global Clarke selections follows from measurable selection on compact solution graphs, and all-seed readout convergence together with endpoint integrability follows from Proposition 4.4(1), proving part (1). For part (2), Proposition 5.5 establishes $\lim_{L\to\infty}\sqrt{2L}\,S_{2L}(\infty)=\kappa_{\rm mir}^h(N)$ for every sequence of measurable selections, while Propositions 5.6(2) and 5.7(1) prove $\kappa_{\rm mir}^{\rm const}(N)>0$ and $\kappa_{\rm mir}^{\rm mix}(N)>0$ for every odd $N\ge3$. Multiplying by $\sqrt{2L}\to+\infty$ immediately yields $(2L)\,S_{2L}(\infty)\to+\infty$. [Measurable selection](../formal/ReLUClarkeExperiment.lean#L34-L53) · [All-seed endpoint](../formal/ReLUClarkeExperiment.lean#L55-L59) · [Integrable contrast](../formal/ReLUClarkeExperiment.lean#L61-L65)
:::

::: {.proof title="Proof of Theorem 3"}
Part (1) is Proposition 5.7(2), part (2) is Proposition 5.6(3), and part (3) is Proposition 5.6(1).
:::
