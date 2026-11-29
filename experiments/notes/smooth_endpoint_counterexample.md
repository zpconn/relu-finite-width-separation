# A bounded smooth activation with a nonintegrable paired endpoint

**Proposition.** There exists a bounded $C^\infty(\mathbb R)$ activation with all derivatives bounded and positive definite population training Gram on the three-node circle grid, for which

$$
    \mathbb E\big[(Y_{1/2}(\infty)-Y_2(\infty))_+\big]=\infty
$$

on the explicit convergent trajectories below, at every sufficiently large width divisible by six under Gaussian mirrored initialization. More precisely, any measurable assignment agreeing with the limits on these trajectories has infinite positive-part expectation. The target is $y_i=1+\cos(2\pi i/3)$. This contradicts a finite unconditional $O(1/m)$ claim for that paired expectation under *only* the stated smoothness and nondegeneracy assumptions.

## The activation

Take a nonnegative smooth bump $\psi$ supported on $[-1,1]$ with $\psi(0)>0$, and a nonnegative smooth cutoff $\chi$ supported on $[-4,4]$ and identically one on $[-2,2]$. For integers $k\ge1$ put $R_k=10^{k+2}$ and $\delta_k=\exp(-R_k^4)$. Define

$$
 \sigma(s)=\psi(s)+\sum_{k\ge1}
    \chi(s-R_k)\big[\delta_k+\delta_k^3(s-R_k)\big].
$$

The supports are disjoint and locally finite. Each derivative of any fixed order is bounded uniformly over $k$. The activation is nonnegative and bounded. For each grid node $x_i$, hidden vectors in a sufficiently small open ball around $10x_i^\perp$ give a feature vector supported only on $i$, positive there. Indeed the other two projections are near $\pm5\sqrt3$, outside every bump. Each ball has positive Gaussian probability, so the population feature Gram is positive definite. The finite-width-scaling reference slope is finite.

## The event and exact training solution

Fix $m$ divisible by six, say $m\ge 48$. Assign exactly $m/6$ independent mirrored pairs to each of the three grid nodes. Both neurons of a pair share their hidden vector and have opposite readouts. On $E_k$, require each assigned hidden vector to lie within distance $1/10$ of $R_k x_i$ and each independent initial readout to have magnitude at most one. The $E_k$ are disjoint, and independence and the Gaussian density give $\mathbb P(E_k)\ge c_m\exp(-C_m R_k^2)$. For the rest of the proof $m$ is fixed, $k\to\infty$, $R=R_k$ and $\delta=\delta_k$. All error constants below are uniform over the indicated event.

Each node has $K=m/3$ initially active neurons. Their positive projection is $z=x_i^\top w$ with $|z-R|\le1/10$ initially. The other node projections are near $-R/2$. As long as $|z-R|<2$ and the perpendicular component stays fixed, those other nodes have zero feature and derivative. The flow therefore splits into three independent groups. In one group introduce the residual clock $dU/dt=(y_i-f_i)/(3\sqrt m)$. Within the linear region let $s=\sigma(z)=\delta+\delta^3(z-R)$ and $b_j=s_j(0)$. The parameter equations give

$$
 \frac{da_j}{dU}=s_j,\qquad
 \frac{dz_j}{dU}=\tau\delta^3 a_j,\qquad
 \frac{ds_j}{dU}=\tau\delta^6 a_j .
$$

Write $\gamma=\sqrt\tau\delta^3$ and $u=\gamma U$. With initial readout $a_{j0}$ the solution is

$$
 a_j=a_{j0}\cosh u+(b_j/\gamma)\sinh u,\qquad
 s_j=b_j\cosh u+\gamma a_{j0}\sinh u.
$$

Mirroring gives $\sum_j a_{j0}b_j=0$. Thus $f_i(u)=\sum_j a_js_j/\sqrt m$ increases from zero, and at its unique crossing $f_i(u_*)=y_i$,

$$
 \sinh(2u_*)=
 \frac{2\sqrt m\, y_i}{\gamma \sum_j a_{j0}^2+\gamma^{-1}\sum_j b_j^2}.
$$

The scalar clock increases to this equilibrium as physical time goes to infinity. Put $\kappa_i=\sqrt m\,y_i/K>0$. Since $b_j=\delta(1+O(\delta^2))$, the last equation gives $u_*=\sqrt\tau\kappa_i\delta+O_m(\delta^3)$. Substitution gives, for both rates,

$$
 a_{j,\tau}(\infty)=a_{j0}+\kappa_i/\delta+O_m(\delta),
 \qquad z_{j,\tau}(\infty)-z_{j0}
       =\tau\kappa_i^2/2+O_m(\delta).
$$

For every intermediate $0\le u\le u_*$, the same hyperbolic formulas bound $|z_j-z_{j0}|$ by $\tau\kappa_i^2/2+O_m(\delta)$, using $|a_{j0}|\le1$. As $\kappa_i\le 6/\sqrt m$ and $\tau\le2$, this bound plus the initial offset is strictly below two for all sufficiently large $k$. No hidden vector reaches an edge of the selected band, and its perpendicular component stays constant. This verifies the flow equations and interpolation on $E_k$ without an assumption about training outside that event.

## The paired circle mean

Let $F(r)=(2\pi)^{-1}\int_0^{2\pi}\sigma(r\cos t)\,dt$. There is a constant $c>0$ such that for every sufficiently large $k$,

$$
   F'(r)\le -c/R_k^2\qquad (R_k-2\le r\le R_k+2).
$$

Indeed the central and all earlier bumps have support strictly inside $(-r,r)$. Their contribution is their integral against $1/(\pi\sqrt{r^2-s^2})$. The radial derivative of this weight is negative and at most $-1/(\pi r^2)$, and the central bump has fixed positive integral. Later bumps do not contribute. Differentiating the angular integral of the current bump shows that its derivative has magnitude at most $C\delta_k$, by its uniform derivative bound. This proves the inequality.

For each assigned neuron, $r_{j,\tau}=\|w_{j,\tau}(\infty)\|$ has the same perpendicular component in both copies, of magnitude at most $1/10$. On these positive projections the derivative of radius with respect to $z$ is at least $1/2$ for large $R_k$. Thus $r_{j,2}-r_{j,1/2}\ge c_m>0$ by the formula for $z_{j,\tau}$ and the positivity of all three target values. Both radii lie in $[R_k-2,R_k+2]$. The paired contribution before width normalization is

$$
 a_{j,1/2}\big[F(r_{j,1/2})-F(r_{j,2})\big]
 +(a_{j,1/2}-a_{j,2})F(r_{j,2})
 \ge \frac{c_m}{\delta_k R_k^2}-C_m\delta_k .
$$

The leading term uses $a_{j,1/2}\ge\kappa_i/(2\delta_k)$. The remainder uses the *difference* of readouts $O_m(\delta_k)$ and boundedness of $F$. In particular, the large factor survives subtraction of the two copies even though their leading readout growth is identical. Summing and dividing by $\sqrt m$ gives $Y_{1/2}-Y_2\ge c'_m/(\delta_k R_k^2)$ on all sufficiently late $E_k$. The positive-part expectation dominates a positive constant times

$$
   \sum_{k\ge k_0(m)}\frac{\exp(R_k^4-C_m R_k^2)}{R_k^2}=\infty .
$$

The divergence uses arbitrarily long convergence times on rare initializations. Fixed polynomial observation horizons and good-event deterministic bounds can still hold. The construction concerns the unrestricted activation class. The named Softplus and GELU experiments have different activation tails.

## What the construction tests for Softplus-2

For $h(z)=\log(1+e^{2z})/2$ there is an exact identity $h'(z)=1-e^{-2h(z)}$. Whenever $0<h\le 1/2$, concavity of $1-e^{-u}$ on $0\le u\le1$ gives $2(1-e^{-1})h\le h'\le2h$. This excludes the small-height, cubic-slope bands used in the proof. On the regular grid, $Q_Nx=0$ and Jensen's inequality gives $Q_N h(w^\top x)\ge h(0)=(\log 2)/2$ for every hidden vector. Any interpolant with all readouts nonnegative therefore satisfies $m^{-1/2}\sum_j a_j\le (Q_N y)/h(0)$. The all-positive readout amplification on $E_k$ is impossible for this activation.

A bound on the training loss alone still permits arbitrarily large population means for signed Softplus readouts. On the three-node grid, take two rotated triples of hidden vectors, all of radius $r$, with angular phases $0$ and $\pi/6$. Each triple's summed training features are constant across nodes, equal to $3q_0(r)$ and $3q_{\pi/6}(r)$, where $q_\phi(r)$ is the grid mean of one feature. As $r\to\infty$, $q_0(r)/r\to1/3$ and $q_{\pi/6}(r)/r\to\sqrt3/6$, by $0\le h(z)-z_+\le h(0)$. Choose any sufficiently large fixed $r$ for which $q_0(r)\ne q_{\pi/6}(r)$. Assign readout $A$ to each unit of the first triple and $-Aq_0(r)/q_{\pi/6}(r)$ to each unit of the second. Their combined training output is zero. Their circle mean is proportional to $A[1-q_0(r)/q_{\pi/6}(r)]$, since rotation preserves the positive circle mean of each unit. These six units can be added at fixed width alongside an interpolator. For example three large hidden vectors pointing at the training nodes have an invertible feature matrix, whose diagonal grows like $r$ and whose off-diagonal entries tend to zero.

This example describes parameter states. Deciding how gradient flow selects among states on rare Gaussian initializations requires an additional trajectory estimate. The Softplus identity and Jensen bound exclude the particular construction above and leave infinite-time integrability for unrestricted signed Softplus-2 flow open.
