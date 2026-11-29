# Does matching the kernel contrast require $m/N^2\to\infty$?

For the actual trained networks at every fixed positive ratio, the signed shortfall converges to the positive profile below for $C\log N\le T_N\le N^{1/20}$. Reaching the predecessor horizon or literal interpolation remains open. [Growing-horizon theorem](critical-growing-horizon.md)

For the trained mirrored ReLU network the asserted necessity does **not follow** from the fixed-grid theorem $\sqrt m\,S_m(N)\to\kappa_N$ and $\kappa_N/N\to L=0.5393043086\ldots$. The available uniform theorem controls a large-width domain that excludes all fixed positive width ratios. We obtain an explicit positive critical profile in a comparison problem that retains live gates and crossings of multiple faces. Its predictions agree with the finite critical-ratio measurements. The actual network has the same critical shortfall on growing schedules $C\log(2N)\le T_N\le N^{1/20}$, for sufficiently large fixed $C$. The endpoint lower bound still requires a signed estimate through interpolation. [Growing-horizon theorem](critical-growing-horizon.md)

## What an endpoint lower bound must control

Let $Q$ and $Q_N$ be the circle and grid averages. At any time set $A_N(f)=N^2(Q-Q_N)f$. With $r_\tau=f_\tau-y$ on the grid and $Y_\tau=Qf_\tau$ there is an exact identity
$$
S_m(N)=c_N-\mathbb E[A_N(f_{1/2})-A_N(f_2)]
          -N^2\mathbb E Q_N(r_{1/2}-r_2).
$$
Interpolation makes the last term zero. Event counts alone do not bound the preceding signed difference. In fact, let $w=R(\cos\phi,\sin\phi)$, $u=\operatorname{wrap}_{\pi}(N\phi)\in[-\pi/2,\pi/2]$, and $h=\pi/(2N)$. For odd $N$ the active arc contains $(N-1)/2$ or $(N+1)/2$ points. Its direction sum has length $1/(2\sin h)$ and points at the nearest multiple $\psi$ of $\pi/N$ to $\phi$. Thus exactly
$$
A_N(f)=m^{-1/2}\sum_j a_j R_j B_N(u_j),\qquad
B_N(u)=N^2\left[\frac1\pi-\frac{\cos(u/N)}{2N\sin h}\right].
$$
The kernel $B_N$ is uniformly Lipschitz and converges to $B(u)=(u^2-\pi^2/12)/(2\pi)$ on the folded cell. Its circle mean is zero. A displacement by an independently prescribed angle, however large in lattice units, still averages to zero against a uniform initial lattice phase. The signed alignment of readouts, angular motion, and the lattice phase matters. [Actual multi-face theorem and endpoint data](threshold-critical.md)

## An exactly specified comparison flow

Drive each finite network's two parameter layers by the *prescribed* deficit
$$D_i^*(t)=A(t)+D(t)\cos\theta_i,\qquad
A=e^{-\lambda_{0,N}t},\quad D=e^{-\lambda_{1,N}t}.$$
Here $\lambda_{j,N}$ are the true eigenvalues of the population grid kernel divided by $N$, at rate $\tau$. The neurons evolve nonlinearly and change gates. Write $V_N=Q_N[D_i^* g_i x_i]$, $g_i\in\partial[w\cdot x_i]_+$, and $\epsilon=1/\sqrt m$. The equations are $\dot a=\epsilon w\cdot V_N$, $\dot w=\epsilon\tau a V_N$. Since the input is prescribed, its output need not interpolate. Define its alias contrast shortfall by
$$S^{\rm prescribed}_{m,N}=c_N-\mathbb E[A_N(f^{\rm prescribed}_{1/2}(\infty))-A_N(f^{\rm prescribed}_2(\infty))].$$

**Proposition.** For mirrored Gaussian pairs and any joint limit $m/N^2\to c\in(0,\infty)$ on odd grids, this shortfall converges to $P(c)=T_2(c)-T_{1/2}(c)$, where
$$
T_\tau(c)=\tau\int_0^\infty e^{-\lambda_0t}\,
\mathbb E\!\left[a^2 H\!\left(\frac{\tau a\sin\phi\ e^{-\lambda_1t}}
                              {4\pi R\lambda_1\sqrt c}\right)\right]dt,\qquad
H(x)=\tfrac12\{x\}(1-\{x\}).
$$
The continuous-circle eigenvalues are $\lambda_0=(2+\tau)/\pi^2$, $\lambda_1=(1+\tau)/8$. The initial $a,R,\phi$ are an independent standard normal, Rayleigh radius and uniform orientation. The statement allows every measurable gate selection in the prescribed equations.

**Angular calculation.** Put $e_\phi=(\cos\phi,\sin\phi)$ and $t_\phi=(-\sin\phi,\cos\phi)$. If the active count is $(N+s)/2$, $s\in\{-1,1\}$, the exact zeroth and first harmonic vector sums are
$$
Q_N(g_i x_i)=\frac{e_\psi}{2N\sin h},\qquad
Q_N(g_i x_i\cos\theta_i)=\frac{e_0}{4}+\frac{s}{4N}\left[e_0-\frac{e_{2\psi}}{\cos(\pi/N)}\right].
$$
They follow by summing $e^{i\theta_i}$ and $e^{2i\theta_i}$ on the active arc. At a ray, adjacent one-sided expressions span the allowed values. Since $\psi=\phi-u/N$, the grid field through its first lattice correction is
$$
V_N=V+N^{-1}t_\phi[-A u/\pi-Ds\sin\phi/2]+O((A+D)/N^2),\qquad
V=Ae_\phi/\pi+De_0/4.
$$
When the angular phase increases by $\pi$ in $N\phi$, $u$ repeats and $s$ changes sign. The second correction therefore has mean zero against any $\pi$-periodic function of that phase. All subsequent time bounds use the integrable envelope $A+D$, whose integral is bounded uniformly for these two rates and all sufficiently large grids.

Here are details of the two-scale passage. First restrict $(a,R)$ to a compact set away from $R=0$. With $p=(a,R,\phi)$ the polar equations read
$$p'=\epsilon\big(R V_N\cdot e_\phi,\;\tau a V_N\cdot e_\phi,\;\tau(a/R)V_N\cdot t_\phi\big).$$
Writing $F(t,p)$ for the same right-hand vector without $\epsilon$ and with $V$ in place of $V_N$, define $p_1(t)=\int_0^t F(s,p(0))ds$. Taylor expansion of the smooth $F$ at the initial point gives $p=p(0)+\epsilon p_1+O(\epsilon^2+\epsilon/N)$ uniformly in time. In particular
$$d(t):=(p_1(t))_\phi=-\frac{\tau a\sin\phi}{4R}\int_0^tD(s)ds.$$
In expressions on the right $a,R,\phi$ now denote their initial values. In the angular equation at the next order one obtains
$$
\frac N\epsilon[\phi(t)-\phi-\epsilon d(t)]
=N\epsilon\!\int_0^t [D_pF(s,p(0))p_1(s)]_\phi ds
+\frac{\tau a}{R}\int_0^t[-A(s)u(s)/\pi-D(s)s_{\rm arc}(s)\sin\phi/2]ds+o(1).
$$
Here $u(s),s_{\rm arc}(s)$ are the folded phase and arc sign at the moving particle. The first term is a smooth function of the macroscopic initial marks, bounded on the cutoff. The remainder follows by Taylor's formula with bounded second derivatives on the cutoff, using $N\epsilon=O(1)$; replacing the continuous prefactors of the bounded lattice terms by their initial values costs $O(\epsilon)$. No differentiation of the sawtooth or arc sign is involved.

The initial phase $N\phi$ modulo $2\pi$ converges jointly with the macro marks to an independent uniform angle $U$. Partition the original orientation integral into $N$ periods to see this for continuous tests. At each time, the moving phase differs by $o(1)$ from $N\phi+N\epsilon d(t)$. Under the limiting product measure the translated phase lies on a jump with probability zero, so the same convergence applies to the sawtooth and arc sign. This also holds under integration in time by the exponential envelope. A particle pinned at a ray is bounded by the two one-sided values and is covered by excluding a vanishing neighborhood of the limiting jump phases.

To evaluate the expected endpoint alias, subtract the leading per-neuron quantity $aR B_N(N\phi+N\epsilon d(\infty))$, with periodic extension understood. Its mean is exactly zero: $(a,\phi)\mapsto(-a,\phi+\pi)$ preserves the Gaussian law and $d$, or, equivalently, swaps the two mirrored readout contributions at the orientation shifted by $\pi$. The remaining quantity is multiplied by $1/\epsilon$ after the neuron average. The first change in $aR$ is a function of the macro marks times $\epsilon$; it multiplies a periodic $B$ with zero phase mean. The phase remainder uses $B'(u)=u/\pi$ away from the two identified ends of the cell. The uniform Lipschitz bound and the null limiting mass at those ends justify taking its derivative in this expectation. The smooth $D_p F$ term integrates to zero against $B'$. The term containing the arc sign also integrates to zero because it is antiperiodic under $U\mapsto U+\pi$, whereas the endpoint derivative is periodic. The sole surviving term is the correlation of two translated sawteeth, with expectation
$$
-\tau\int_0^\infty A(t)\,\mathbb E\left[a^2 C\left(\frac{d(\infty)-d(t)}{\sqrt c}\right)\right]dt,\quad
C(v)=\frac{1}{\pi^2}\mathbb E_U[\operatorname{wrap}_\pi(U)\operatorname{wrap}_\pi(U+v)]
       =\frac1{12}-H(v/\pi).
$$
The last equality follows by splitting the uniform phase integral at its wrap point. This proves the limiting single-copy alias is $-\tau/(12\lambda_0)+T_\tau(c)$ on removing the cutoff. The difference of the two constant offsets is exactly $\lim_N c_N=\pi^2/40$.

For cutoff removal let $W=|a|+R$. Parameter displacement is at most $C\epsilon W$ by Grönwall and the bounded integrated forcing. On $R>2C\epsilon W$, radius stays above $R/2$. Directly in the angular equation the difference between the true angle increment and $\epsilon d(t)$ is bounded by
$$C\epsilon^2 W^2/R^2+C\epsilon |a|/(N R)+C\epsilon^2 W/(N R).$$
Indeed, the angular variation is at most $C\epsilon W/R$, the change in $a/R$ is at most $C\epsilon W^2/R^2$, and the difference of grid and continuous vector fields is $O((A+D)/N)$. Hence the centered single-neuron integrand after scaling by $1/\epsilon$ is bounded by $C(W^2+|a|W^2/R)$ for $N\epsilon$ bounded. This is integrable under the Gaussian law. The population excluded by $R\le 2C\epsilon W$ contributes $O(\epsilon^2)$ to the centered expectation: on it $R\le C'\epsilon |a|$, the scaled amplitude is at most $C''a^2$, and the conditional small-ball probability of $R$ is $O(\epsilon^2a^2)$. These estimates justify compact exhaustion.

## Sign and limits of the profile

For each nonzero fixed $a\sin\phi/R$, set $D_\tau=\tau|a\sin\phi|/(4\pi R\lambda_1\sqrt c)$ and $p_\tau=\lambda_0/\lambda_1$. Changing variable $x=D_\tau e^{-\lambda_1t}$ writes the contribution to $T_\tau$ as a common positive prefactor $a^2\tau/(\lambda_1D_\tau)$ times
$$\int_0^{D_\tau} (x/D_\tau)^{p_\tau-1} H(x)dx.$$
Here $D_2=2D_{1/2}$ and $1<p_2<p_{1/2}$. Put $D=D_{1/2}$. On the overlap $[0,D]$ the fast weight is at least $q=2^{1-p_2}$ times the slow weight. On $[D,2D]$ it is at least $q$. Moreover $\int_D^{2D}H\ge \frac13\int_0^D H$ at every $D>0$. For $D\ge1$ use $\lfloor D\rfloor$ full periods, each of area $1/12$, and $H\le1/8$. For $D\le1$, the least integral over a circular interval of length $D$ is attained when centered at the zero, and equals $D^2/8-D^3/24$, whereas $\int_0^D H\le D^2/4$. Thus $T_2\ge(4q/3)T_{1/2}>T_{1/2}$ since $p_2=32/(3\pi^2)$. The profile is continuous and strictly positive on $(0,\infty)$.

At $c\downarrow0$, periodic averaging in the integrable $e^{-\lambda_0t}$ weight gives $T_\tau\to\tau/(12\lambda_0)$, hence $P(0+)=\pi^2/40$. This is a limit **of the profile**; the proposition kept $c$ fixed and positive. At $c\to\infty$, $H(x)\sim |x|/2$ and $H(x)\le |x|/2$. Using $\mathbb E[|a|^3 |\sin\phi|/R]=4/\pi$ gives $\sqrt c\,T_\tau(c)\to\tau^2/[2\pi^2\lambda_1(\lambda_0+\lambda_1)]$ and $\sqrt c\,P(c)\to L$. Both limits match the corresponding population and isolated-face constants.

## Numerical comparisons

The table compares the profile with previously archived full nonlinear trajectories. These are pointwise Student intervals across 32 seed families. The profile computation averages 12 independent randomized Sobol estimates, each with $2^{15}$ points and direct piecewise integration of $H$ over the exponential clock. [Profile calculation](../threshold-necessity.py) · [Nine ratios](../results-next/threshold-necessity.csv) · [Full network](../results/threshold-critical-summary.csv)

| Ratio $c$ | Profile $P(c)$ | Full network, $N=21$ | Isolated faces, $N=21$ |
|---:|---:|---:|---:|
|2|0.180649|0.1656 [0.0656, 0.2656]|0.3790|
|8|0.122985|0.1235 [0.0982, 0.1489]|0.1895|
|32|0.073956|0.0761 [0.0682, 0.0840]|0.0947|

An independent comparison evolves the prescribed nonlinear particle coordinates using the two exact trigonometric grid sums, Heun steps $1/16$ and $T=48$ at $c=8$. With eight scrambles of 2,048 mirrored pairs each, the resulting finite-time prescribed shortfalls are 0.11997, 0.12448 and 0.12758 at $N=21,81,255$, with scramble standard errors 0.00391, 0.00751 and 0.00697. This tests the new lattice-force formula and sign conventions at finite grids. [Prescribed-particle calculation](../threshold-prescribed.py) · [Per-scramble results](../results-next/threshold-prescribed.csv)

## What would establish actual necessity?

**Conditional corollary.** Suppose that on every sequence of even widths with $m/N^2\to c\in[0,\infty)$, the actual paired alias shortfall converges to $P(c)$, using the continuous extension at zero, and $N^2\mathbb E Q_N(r_{1/2}-r_2)\to0$. Then relative recovery of the infinite-width contrast implies $m/N^2\to\infty$. Indeed every sequence with a bounded-ratio subsequence has a subsubsequence converging to such a $c$, on which $S_m/c_N\to P(c)/(\pi^2/40)>0$. An absolute transfer bound with limsup strictly below $P(c)$ also suffices. If an argument presupposes $m\to\infty$, bounded widths need their own exclusion to make a claim covering all widths.

At every fixed positive ratio, the signed actual-minus-prescribed alias at a fixed time converges to zero in mean absolute value. The common residual error is paired with an empirical sawtooth-weighted gate row whose grid RMS norm vanishes by equidistribution. Therefore taking the large-grid limit first and then sending training time to infinity gives the positive profile for the actual alias. A quantitative transfer then gives the same alias profile for every $T_N\to\infty$ with $T_N\le N^{1/20}$. When $T_N\ge C\log(2N)$, the scaled terminal grid mean also vanishes: on these schedules the full actual signed slope has shortfall $P(c)>0$, so recovery along sequences bounded away from zero width ratio requires $m/N^2\to\infty$. The interpolation endpoint and the predecessor horizon of order $N^2\log N$ extend beyond this bound. The actual residual can include modes with decay times of order $N^2$, while the prescribed deficit has a grid-independent integrated time budget. The remaining condition is that the signed late-time alias change and the signed terminal grid error together have limiting absolute size strictly below $P(c)$. A separate bound is also needed for sequences with $m/N^2\to0$. An explicit $2N$-neuron function vanishes identically on the grid yet has limiting scaled circle alias $\pi/8$, so interpolation and harmonic parity alone cannot provide the signed tail estimate. [Growing horizons and frozen resolvent bound](critical-growing-horizon.md) · [Endpoint obstruction](critical-feedback.md) · [Large-width uniform result](uniform-width.md)

**Countermodel to the proposed inference.** Take any candidate array agreeing with the known theorems and recorded measurements, including the actual shortfalls themselves. Take a smooth bump $0\le\chi\le1$ supported within $(3,5)$ with $\chi(4)=1$. Beyond every grid in the finite measurement archive, multiply the array by $1-\chi(m/N^2)$. Interpret the candidate array as endpoint values and keep its bounded-time arrays fixed. The hypotheses supply no uniform bound that ties those arrays to the endpoints along the bump. For example one may ramp in the endpoint modification at times beyond $N^3$, leaving every fixed-time limit intact. All measured values stay the same. Each fixed-grid wide limit is identical, as are all jointly growing theorems with $m/N^2\to\infty$ and the finite-ratio sequences $2,8,32$. Nevertheless at the even widths $m=4N^2$ the modified shortfall is identically zero on all sufficiently large odd grids. This is a countermodel to deducing necessity from those results, not a counterexample to the ReLU dynamics. The positive profile above provides a model-specific candidate for the missing signed theorem.
