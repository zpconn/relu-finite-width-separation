# Critical-width feedback in the signed circle average

Let $A_N(f)=N^2(Q-Q_N)f$ be the scaled difference between the circle and grid means. Take odd grids, mirrored standard Gaussian pairs, $m/N^2\to c\in(0,\infty)$, $y_i=1+\cos\theta_i$, and either layer rate $\tau=1/2,2$. Write $f_t$ for the actual trained network and $\widetilde f_t$ for the same initial neurons driven by the deterministic population deficit $D^*(t)$. For every fixed $T<\infty$,

$$ \mathbb E\big|A_N(f_T)-A_N(\widetilde f_T)\big|\longrightarrow0. \tag{1} $$

The coupling uses the same initial mirrored pairs. The result allows any measurable compatible gate selections in the two evolutions. In particular the actual alias has the same **iterated** critical limit as the prescribed alias. If $P(c)>0$ is the prescribed shortfall profile for the paired rates, then

$$ \lim_{T\to\infty}\lim_{N\to\infty}\left\{c_N-\mathbb E\big[A_N(f_{1/2,T})-A_N(f_{2,T})\big]\right\}=P(c). \tag{2} $$

The signed conclusion uses the common residual that drives every particle. At fixed $T$ the grid need not interpolate. The limit of the trained interpolation endpoints takes the training-time limit in the opposite order. [Prescribed profile and its positivity](threshold-necessity.md)

## Residual estimate on a fixed interval

Put $\epsilon=m^{-1/2}$, $D=y-f|_{\mathrm{grid}}$, $e(t)=D(t)-D^*(t)$ and use the grid RMS norm. For every fixed $T$ and integer $p\ge2$,

$$ \left\|\sup_{t\le T}\|e(t)\|\right\|_{L^p}\le C_{T,p}\epsilon. \tag{3} $$

Loss dissipation bounds $\|D\|$ and the per-neuron displacement is at most $C_T\epsilon W$ where $W=|a(0)|+\|w(0)\|$. Each unnormalized initial Gram entry has sampling error $O_{L^p}(\epsilon)$, by the centered Gaussian-moment bound on the independent pairs. Uniformly up to $T$, motion changes an entry by at most $C_T$ times the empirical average of $W^2$ multiplied by $\epsilon+1_{E_i}+1_{E_j}$, with $E_i=\{|w(0)\cdot x_i|\le C_T\epsilon W\}$. For every fixed $k$, $\mathbb E[W^k 1_{E_i}]=O_{T,k}(\epsilon)$. The $L^p$ norm of the empirical tube average is $O_{T,p}(\epsilon)$: in its $p$th moment, a term with $b$ distinct pair labels costs $O_{T,p}(m^{b-p}\epsilon^b)$, and $m\epsilon\ge1$. Using the normalized Frobenius norm and Minkowski's inequality for the sum of entry squares avoids any maximum over nodes. Thus $\|\sup_{t\le T}\|A_t-A^*\|\|_{L^p}\le C_{T,p}\epsilon$. Apply Duhamel with the contractive actual propagator and the bounded $L^1$ reference input $D^*$. This proves (3). [Finite-time gate localization](threshold-critical.md)

## Transfer of the signed alias

Use the exact single-neuron alias representation $aR B_N(N\phi)$, with $R=\|w\|$, $\phi=\arg w$ and the periodic folded phase convention in the prescribed-profile proof. The network alias is the neuron average times $1/\epsilon$. The functions $B_N$ are uniformly Lipschitz and $B'_N$ converges uniformly on the open folded cell to $B'(u)=u/\pi$, with $u=\operatorname{wrap}_\pi(N\phi)$. The derivative can jump at cell boundaries.

First restrict initial marks to $R\ge\delta$, $W\le M$ and to the event $\sup_{t\le T}\|e(t)\|\le K\epsilon$, with all three cutoffs fixed. Denote the actual and prescribed polar triples by $p_a,p_p$ and write $p=(a,R,\phi)$ for the initial one. For both evolutions,

$$ p_\bullet(t)=p+\epsilon p_1(t)+O_{T,\delta,M,K}(\epsilon^2+\epsilon/N),\qquad
 d(t)=(p_1(t))_\phi=-\frac{\tau a\sin\phi}{4R}\int_0^t e^{-\lambda_{1,N}s}\,ds. \tag{4} $$

In the equations with deficit $D^*$ the difference between the sector-summed force and its smooth circle force is uniformly $O_T(1/N)$, including either one-sided force or a convex combination on a ray. The actual deficit adds $O_T(K\epsilon)$ to that force. Integrate the equations once and use Lipschitz continuity of the circle force in the polar variables on the cutoff. This gives (4) and puts both scaled phases within $O_{T,\delta,M,K}(\epsilon)$ of the same phase $u_0(t)=N\phi+N\epsilon d(t)$ modulo $2\pi$.

Subtract the two angular equations and multiply the difference of angles by $N/\epsilon$. The smooth circle fields differ by $O(N(\epsilon^2+\epsilon/N))=o(1)$ in these units by (4). The $1/N$ correction to the prescribed grid field uses only the bounded sawtooth $u$ and the alternating arc sign, times smooth bounded factors. For the two paths its difference tends to zero in time-integrated **empirical mean absolute value**. Away from the jumps this follows from (4). The other particles are bounded by a constant times the indicator that the reference phase $u_0(t)$ lies within $O_{T,\delta,M,K}(\epsilon)$ of a jump. At each fixed $t$ its expectation tends to zero since $(\phi,N\phi\bmod 2\pi)$ converges to an independent pair of uniform angles, jointly with the other Gaussian marks. The translation $N\epsilon d(t)$ has a continuous limiting function of the retained marks. Dominated convergence applies to the time integral. One-sided forces during contact satisfy the same envelope. The $O_T(1/N^2)$ terms of the grid field vanish after this scaling. [Explicit two-scale field](threshold-necessity.md)

The additional force from $e(t)$ in the actual angular equation may use the initial radius, readout, angle and masks. Replacing continuous factors costs $O_{T,\delta,M,K}(N\epsilon^2)$. On the cutoff the total angular motion is $O_{T,\delta,M}(\epsilon)$, so the initial and moving masks differ at $O_{T,\delta,M}(1+N\epsilon)$ grid nodes, including ray contacts. Cauchy–Schwarz bounds the mask replacement error by $C N\int_0^T\|e\|\sqrt{(1+N\epsilon)/N}=o(1)$. Thus the remaining scaled angle displacement is

$$ \frac{N}{\epsilon}(\phi_a(T)-\phi_p(T))=
  N\tau \frac aR \int_0^T Q_N\!\left[e_i(t)g_i^0\sin(\theta_i-\phi)\right]dt+o(1), \tag{5} $$

where the remainder is negligible in empirical mean absolute value on the cutoffs, in expectation. It is bounded uniformly there. In the endpoint alias, the difference of the two $aR$ amplitudes is $O_{T,\delta,M,K}(\epsilon^2+\epsilon/N)$ by (4), and the common amplitude may be replaced by its initial value in the term multiplying (5). The difference of the two periodic $B_N$ values uses derivative $B'(\operatorname{wrap}_\pi u_0(T))$ plus an error negligible in the same empirical sense: both terminal phases are $O(\epsilon)$ from $u_0(T)$ and the limiting phase has zero mass at the derivative jump.

Consequently the contribution of the leading term on the cutoffs is

$$ \tau N\int_0^T Q_N[e_i(t)F_{N,i}]\,dt,\qquad
 F_{N,i}=\frac1m\sum_j 1_{\{R_j\ge\delta,W_j\le M\}}\,a_j^2 B'(\operatorname{wrap}_\pi u_{0,j}(T))
                g_{ij}^0\sin(\theta_i-\phi_j). \tag{6} $$

We have $\|F_N\|_{L^2(\mathbb P;\mathrm{RMS})}\to0$. The centered row has mean squared RMS norm $O_{\delta,M}(1/m)$ by independence across pairs. Its deterministic mean tends uniformly to zero across nodes. Along any sequence of maximizing grid angles take a subsequence converging to $\theta$. Equidistribution in the initial angle makes the terminal fast phase uniform conditional on the macro marks. The factor $B'$ then has zero conditional mean. The half-circle mask at the limiting angle and the folded phase have discontinuity sets of limiting probability zero, so the bounded integral converges. Finally Cauchy–Schwarz and (3) bound the expectation of the absolute value of (6) by $C_T N\epsilon\|F_N\|_{L^2(\mathbb P;\mathrm{RMS})}\to0$. Independence between the learned residual and this row is unnecessary.

To remove the cutoffs, let $K_N=\epsilon^{-1}\sup_{t\le T}\|e(t)\|$. For each branch of either evolution subtract the common initial quantity $aR B_N(u_0(T))$ before dividing the difference by $\epsilon$. On $R>2C_T\epsilon W$ the scaled absolute value of the remainder for either evolution is bounded by

$$ C_T\left(W^2+|a|W^2/R+K_N W^2\right). $$

In fact the angular increment minus $\epsilon d(T)$ from the prescribed part is bounded by $C_T(\epsilon^2 W^2/R^2+\epsilon(|a|+\epsilon W)/(NR))$ along either path. The extra deficit contributes at most $C_T\epsilon^2 K_N (|a|+\epsilon W)/R$. Multiply by $N|a|R/\epsilon$ using $N\epsilon=O(1)$ and the uniform Lipschitz bound for $B_N$; the amplitude change alone costs $C_T W^2$. The first two envelope terms are integrable under the Gaussian mark distribution, and $K_N$ has bounded moments by (3). The empirical average of the first two terms has a bounded $p$th moment for some $1<p<2$, since the radial law has density $O(R)$ at zero. Hölder's inequality thus removes $K_N>K$ uniformly as $K\to\infty$. For initial mark tails, use their ordinary Gaussian integrals and Cauchy–Schwarz for $K_N$ times the empirical tail average of $W^2$. On $R\le2C_T\epsilon W$ the scaled amplitude is at most $C_T W^2$ and its Gaussian mean on this event is $O_T(\epsilon^2)$. This proves (1).

The prescribed alias formula applies at finite $T$ with both time integrals stopped at $T$ and sawtooth translation $d(T)-d(t)$. Its limit as $T\to\infty$ is the stated prescribed profile by exponential domination. Applied to both rates, (1) proves (2).

## The interpolation constraint leaves a signed tail

Here is an exact finite-network obstruction to a purely interpolation-based bound. Every homogeneous circle ReLU network has only its first harmonic and even harmonics. For odd $N$ form the orbit of $N$ neurons

$$ F_\delta(\theta)=\frac1N\sum_{i=0}^{N-1}[\cos(\theta-\theta_i-\delta)]_+. $$

Its value on the grid is constant. The orbit sum gives $F_0(\theta_i)=1/(2N\sin h)$ and $F_h(\theta_i)=\cos h/(2N\sin h)$ with $h=\pi/(2N)$, whereas $QF_0=QF_h=1/\pi$. Hence $h_N=F_h-(\cos h)F_0$ vanishes on every training node and $A_N(h_N)=N^2(1-\cos h)/\pi\to\pi/8$. Negating or scaling its readouts changes the sign or size. It uses $2N$ neurons with bounded sum of absolute coefficients. It can also be added to an interpolant for $1+\cos\theta$ within $O(N)$ neurons: a scalar multiple of $F_0$ gives the grid constant and two opposite ReLUs represent the cosine. Both examples embed in any width proportional to $N^2$ for large $N$. This construction concerns network functions; it does not assert that the actual gradient flow reaches either endpoint. Interpolation and parity alone leave precisely the order-one ambiguity at issue.

Write $L_N$ for the expected paired change of the two aliases between $T$ and infinity, slow minus fast, and $G_N=N^2\mathbb E Q_N(r_{1/2}(\infty)-r_2(\infty))$. A sufficient condition for nonrecovery at a fixed finite $c$ is

$$ \limsup_{T\to\infty}\limsup_{N\to\infty}|L_N(T)+G_N|<P(c). $$

In particular a vanishing signed tail and vanishing terminal grid error imply the exact endpoint profile. The slow-mode gap is of order $N^{-2}$, and neither (3) nor the cutoff feedback estimate is uniform through that time scale. A quantitative form of the feedback estimate reaches deterministic times $C\log(2N)\le T_N\le N^{1/20}$ and proves convergence of the full signed slope there. Controlling the subsequent motion to interpolation at fixed positive ratio remains open. [Growing-time theorem](critical-growing-horizon.md) · [Measured late-time change](critical-tail-audit.md)
