# Smooth gradient flow at long times

Fix an odd regular circle grid of size $N\ge3$, a deterministic target with grid mean one, and hidden rates $\tau=1/2,2$. The readout rate is one. Write $Q_N$ for the grid mean and $Q$ for the uniform circle mean. Both copies start from $f_0=m^{-1/2}\sum_j a_j\sigma(w_j^\top x)$. The triples $(a_j,w_j)\in\mathbb R^3$ are independent standard Gaussians under ordinary initialization. Under mirrored initialization there are $m/2$ independent triples and their partners $(-a_j,w_j)$. Define

$$
X=1-Q_N f_0,\qquad D_m(t)=N^2 Q(f_{1/2,t}-f_{2,t}),\qquad
s_m(t)=\frac{\mathbb E[X D_m(t)]}{\mathbb E X^2}.
$$

Let $c_N(t)$ be the population-kernel slope at the same time and $c_N=c_N(\infty)$. Constants below can depend on $N$, the target, activation and rates. The estimates concern a signed expectation. The realized initial kernel also has sampling fluctuations.

## Positive theorem

Suppose $\sigma$ is twice continuously differentiable, $\sigma'$ and $\sigma''$ are bounded, and $\sigma''$ is globally Lipschitz. In particular, bounded first through third derivatives suffice for a $C^3$ activation. Suppose the two population training Gram matrices, each divided by $N$, have smallest eigenvalue at least $\lambda>0$.

1. There are constants $c,C>0$ such that, under either Gaussian initialization, $|s_m(t)-c_N(t)|\le C/m$ uniformly over deterministic times $0\le t\le e^{cm}$. For $(\log m)/\lambda\le t\le e^{cm}$ the same bound holds with $c_N$. For fixed $H$ the additional population truncation error is at most $C e^{-\lambda H}$.
2. There are common initialization events $G_m$ with $\Pr(G_m^c)\le C e^{-cm}$ on which both trajectories converge to interpolating parameters. Uniformly over $0\le t\le\infty$ and all sufficiently large $m$,

   $$
   \left|\frac{\mathbb E[\mathbf{1}_{G_m}X D_m(t)]}
                    {\mathbb E[\mathbf{1}_{G_m}X^2]}-c_N(t)\right|
   \le C/m .
   $$

   For each mirrored draw the entire first variation of the kernel along any common leading residual path cancels. A pathwise $C/m$ error relative to the realized empirical-kernel predictor holds on the further event of a bounded empirical fourth moment, whose complement has probability $O_k(m^{-k})$ for every $k$. The signed expected bound includes the separate empirical-kernel bias.
3. Suppose additionally that the two circle readouts converge almost surely. The unconditional estimate $|s_m(\infty)-c_N|\le C/m$ follows if $\mathbb E[\mathbf{1}_{G_m^c}|XD_m(\infty)|]=O(1/m)$. A sufficient condition in terms of trajectory length or loss decrease is given below.

### Proof of the time and probability bounds

Use the grid loss $L=\|r\|_N^2/2$, $r=f|_{\mathrm{grid}}-y$, $\|r\|_N^2=Q_N r^2$, and normalized parameters $p=(a,w/\sqrt\tau)$ in which $\dot p=-\nabla_p L$. Let $\epsilon=m^{-1/2}$, $B_j=1+|a_j(0)|+\|w_j(0)\|$, $M_s=m^{-1}\sum_j B_j^s$, $R=\|r(0)\|_N$, and $U(t)=\int_0^t\|r(s)\|_N\,ds$. For $h_x=\sigma(w^\top x)$ the kernel atom, neuron velocity field and directional derivative in the coordinates $(a,w)$ are

$$
\psi_{uv}=h_u h_v+\tau a^2\nabla h_u\cdot\nabla h_v,\qquad
V_i=(h_{x_i},\tau a\nabla h_{x_i}),\qquad T_{uvi}=D\psi_{uv}\,V_i .
$$

Write $K(t)=(\overline\psi_{x_i x_j}/N)_{ij}$ and $q(t)=(Q^u\overline\psi_{u x_i}/N)_i$, with bars denoting neuron averages. Denote their initial values by $K_0,q_0$ and their expectations at initialization by $K_*,q_*$. Each rate uses its own kernel. The equations $\dot r=-K(t)r$, $(Qf)'=-q(t)r$, and $\dot{\overline\psi}_{uv}=-\epsilon Q_N^i(r_i\overline T_{uvi})$ are exact. On $1+|a|+\|w\|\le b$, $|T|\le C b^3$ and the Lipschitz constant of $T$ is at most $C b^3$, uniformly in the inputs. This uses the Lipschitz bound on $\sigma''$ to estimate differences of $D\psi$.

**Coercivity from bounded initial neurons.** Select a fixed $b_0$ so that the expected initial Gram restricted to $B_j\le b_0$, with its original $1/m$ normalization, has minimum eigenvalue at least $3\lambda/4$ at both rates. Such a cutoff exists by dominated convergence. Its summands are bounded independent positive semidefinite matrices under ordinary initialization. Mirrored pairs contribute two identical atoms. The bounded-variable exponential tail bound applied entrywise in fixed dimension shows that both restricted empirical matrices have minimum eigenvalue at least $\lambda/2$ outside a set of probability $C e^{-c_0 m}$. Also $R\le d\sqrt m$ outside a set of the same form for each fixed $d>0$. Under mirroring $R=\|y\|_N$. Under ordinary initialization each centered summand $a_j h_{x_i}$ has a moment generating function near zero since $|h_{x_i}|\le C(1+\|w_j\|)$. Apply the exponential Markov inequality to its empirical mean at each grid point. Use the intersection of these events as $G_m$.

Retain the same subset of neurons throughout training. While its minimum eigenvalue is at least $\lambda/4$, the full Gram dominates it, so $U(t)\le4R/\lambda$. The parameter ODE and Gronwall bound each neuron's displacement by $B_j(e^{C\epsilon U(t)}-1)$, enlarging $C$ for the sum norm. For the retained neurons this is at most $b_0(e^{4Cd/\lambda}-1)$. Local Lipschitz continuity of kernel atoms on that fixed compact set makes the restricted Gram displacement strictly smaller than $\lambda/4$ for sufficiently small fixed $d$. Continuity closes the bootstrap for all times. Global finite-time existence follows from the energy estimate below. Choose $d$ also so that $\epsilon U\le1$. Each neuron's velocity is integrable and the residual decays exponentially, proving interpolation and convergence on $G_m$.

**Dynamical error.** Let $F$ be the maximum absolute initial $\overline T$ over the finitely many grid entries and the circle-integrated entries $Q^u\overline T_{u x_i l}$. For reflection $P(a,w)=(-a,w)$ we have $\psi_{P\theta}=\psi_\theta$ and $V_i(P\theta)=-P V_i(\theta)$, giving $T(P\theta)=-T(\theta)$. Thus $F=0$ exactly under mirroring. For ordinary draws $\|F\|_{L^2}=O(m^{-1/2})$ by independence and centering. On $G_m$ the displacement bound and the Lipschitz estimate give $|\overline T(t)-\overline T(0)|\le C\epsilon M_4 U(t)$, also for the integrated entries. Integrating the exact kernel equation gives

$$
\delta=\sup_t(\|K(t)-K_0\|+\|q(t)-q_0\|)
\le C(\epsilon F R+\epsilon^2 M_4 R^2).
$$

The empirical-kernel predictor $Y^0(t)$ uses $K_0,q_0$ and the same initial function. Duhamel's formula and $\|e^{-K_0t}\|\le e^{-\lambda t/2}$ bound $\int_0^\infty\|r(t)-e^{-K_0t}r(0)\|_N\,dt$ by $C R\delta$. Since $\|q_0\|\le C M_2$, the output error is at most $C(1+M_2)R\delta$ throughout $G_m$. Every fixed moment of $M_s,R,X$ is uniformly bounded in $m$. In particular $f_0$ is a normalized sum of centered independent variables with all moments in the ordinary case. Cauchy–Schwarz applied to $F$ and $|X|(1+M_2)R^2$ now gives $\mathbb E[\mathbf{1}_{G_m}|X|\,|Qf(t)-Y^0(t)|]\le C/m$. Under mirroring $F=0$. Requiring $M_4\le 2\mathbb E B_1^4$ gives the mirrored pathwise bound since $R$ is deterministic. The centered $2k$th moment of $M_4$ is $O_k(m^{-k})$ by independence of neurons or pairs.

**Static error.** Put $P_t(K,q)=q\int_0^t e^{-Ks}\,ds$. Rotation invariance makes $P_t(K_*,q_*)$ a constant row, hence the paired population contrast for the same $f_0$ equals $c_N(t)X$. On $G_m$ the segment from $K_0$ to $K_*$ has minimum eigenvalue at least $\lambda/2$. Expand $P_t(K_0,q_*)$ to first order in $K_0-K_*$, then add $(q_0-q_*)\int_0^t e^{-K_0s}ds$. The nonlinear remainder is at most

$$
C\left(\|K_0-K_*\|^2+\|q_0-q_*\|\,\|K_0-K_*\|\right).
$$

Indeed the first two Fréchet derivatives of $e^{-Ks}$ have bounds $s e^{-\lambda s/2}$ and $s^2 e^{-\lambda s/2}$ per unit perturbation, integrable up to $s=\infty$. Fourth moments of the empirical deviations are $O(m^{-2})$, so the remainder weighted by $|X|R$ has expectation $O(1/m)$ there.

The linear row $L_m$ is centered before restriction to $G_m$. Under mirroring $f_0=0$. Under ordinary initialization condition on $(|a_j|,w_j)_j$, which fixes $L_m$. With $H_j=(h_{x_i}(w_j))_i$ and $v=\mathbf{1}/N$, averaging the independent signs gives

$$
\mathbb E_{\mathrm{signs}}[X(y-f_0|_{\mathrm{grid}})]
=y+C_m v,\qquad C_m=m^{-1}\sum_j a_j^2H_jH_j^\top .
$$

The weighted linear contribution is therefore $\mathbb E[L_m(C_m-\mathbb E C_m)v]=O(m^{-1})$ by Cauchy–Schwarz. The truncation on $G_m$ is imposed after this unconditional calculation by subtracting the original weighted linear term on $G_m^c$, exponentially small by its moment bound. Since $\mathbb E X^2\ge1$ and $\mathbb E[X^2\mathbf{1}_{G_m^c}]$ is exponentially small, this proves assertion 2 and, given its exceptional-seed hypothesis, assertion 3. [Empirical and population comparison](smooth-theorem.md)

**Exceptional seeds at finite times.** Energy gives $\int_0^t\|\dot p\|^2ds\le R^2/2$, hence $\|p(t)-p(0)\|\le R\sqrt{t/2}$, precluding finite-time blowup. Linear growth of $\sigma$ and bounded $\sigma'$ give $\|\nabla_p Qf\|\le C(1+\|p\|/\sqrt m)$ and

$$
|Qf(t)-Qf(0)|\le C R\sqrt t\,[1+\|p(0)\|/\sqrt m+R\sqrt{t/m}].
$$

Consequently $\|X[D_m(t)-c_N(t) X]\|_{L^2}\le C(1+t)$ on the entire Gaussian law. For $t\le e^{cm}$ with $c<c_0/2$, Cauchy–Schwarz bounds the contribution on $G_m^c$ by $C(1+t)e^{-c_0m/2}=o(1/m)$. Finally $|c_N(t)-c_N|\le C e^{-\lambda t}$ follows from the population semigroup. This proves assertion 1.

## A loss-decrease criterion for the unconditioned endpoint

Let $\ell_\tau=\int_0^\infty\|\dot p_\tau\|\,dt$. If for some fixed $\eta>0,A<\infty$ both rates satisfy

$$
\mathbb E[\mathbf{1}_{G_m^c}\ell_\tau^{\,2+\eta}]\le C m^A,
$$

then both parameter limits exist almost surely and $|s_m(\infty)-c_N|\le C/m$. On $G_m$ convergence is already proved. On $G_m^c$ integration of the gradient bound gives $|Q f(\infty)-Q f(0)|\le C\ell_\tau(1+\|p(0)\|/\sqrt m+\ell_\tau/\sqrt m)$. By Hölder and Gaussian initial moments, $XD_m(\infty)\mathbf{1}_{G_m^c}$ has a $1+\eta'$ moment polynomial in $m$ for some $\eta'>0$. A second application of Hölder against $\Pr(G_m^c)\le Ce^{-c_0m}$ proves assertion 3. For bounded $\sigma$, an exceptional length moment of order $1+\eta$ suffices, since $|Qf(\infty)|\le\|\sigma\|_\infty\|a(\infty)\|_2$.

For example, suppose on exceptional trajectories $r^\top K(t)r\ge\kappa_\tau\|r\|_2^2$ whenever $r\ne0$, with an initialization-dependent $\kappa_\tau>0$. Then $\|\dot p\|^2=r^\top K(t)r/N\ge2\kappa_\tau L$ and $-\dot L=\|\dot p\|^2$. Integration gives $\ell_\tau\le R/\sqrt{\kappa_\tau}$ and interpolation. A polynomial bound on $\mathbb E[\mathbf{1}_{G_m^c}\kappa_\tau^{-(1+\eta)}]$ is sufficient, or an inverse moment of order $1/2+\eta$ for bounded activations. A trajectory-independent way to certify a particular seed is to lower-bound $K(p)\succeq\kappa_\tau I$ throughout the closed ball about $p(0)$ of any radius $b>R/\sqrt{\kappa_\tau}$. The length inequality before first exit confines the entire trajectory to that ball.

A positive limiting loss is also allowed. If $L_*=\lim_t L(t)$ and $\|\dot p\|\ge (L-L_*)^\theta/H_m$ for almost every time with $L>L_*$, fixed $0\le\theta<1$ and $H_m>0$, then changing variables from time to loss gives $\ell_\tau\le H_m(L(0)-L_*)^{1-\theta}/(1-\theta)$. Moments of $H_m$ of order strictly greater than two, or strictly greater than one for bounded $\sigma$, with polynomial growth on $G_m^c$, imply the corresponding length condition by Hölder. This certifies the paired expected slope even when exceptional seeds converge without interpolating.

## Which activations satisfy the population hypothesis?

On an odd regular grid, $\sigma^{(N-1)}(0)\ne0$ for an activation smooth near zero suffices. A null vector $d$ for the Gaussian feature Gram would imply $\sum_i d_i\sigma(w^\top x_i)=0$ almost surely and hence everywhere by continuity and full support. Put $w=s(\cos t,\sin t)$ and differentiate $N-1$ times at $s=0$. With $\theta_i=2\pi i/N$, this gives $\sum_i d_i\cos^{N-1}(t-\theta_i)=0$ for all $t$. The Fourier frequencies $-(N-1),-(N-3),\ldots,N-1$ have nonzero binomial coefficients and cover every residue modulo odd $N$. All discrete Fourier coefficients of $d$ vanish. The feature Gram is positive definite and the hidden-gradient Gram adds a positive semidefinite matrix.

Softplus at every fixed $\beta>0$ and exact GELU satisfy this test for all odd $N\ge3$. The derivative of Softplus is $(1+\tanh(\beta z/2))/2$. In $\tanh t=\sum_{j\ge1}(-1)^{j-1}c_j t^{2j-1}$ one has $c_1=1$ and $(2j-1)c_j=\sum_{u+v=j} c_u c_v>0$ for $j\ge2$, by $(\tanh)'=1-\tanh^2$. For GELU use $z\Phi(z)=z/2+z(2\pi)^{-1/2}\int_0^z e^{-s^2/2}ds$. Both have nonzero coefficients of every positive even degree at zero and bounded first through third derivatives. This establishes the finite-horizon and typical-seed assertions for those named activations. The all-seed trajectory moment for their literal infinite-time slope remains open.

## Negative theorem and quantifiers

There is **one fixed nonnegative bounded** $C^\infty$ activation with every derivative bounded and positive definite population training Gram at $N=3$ such that for every $m\ge48$ divisible by six the mirrored loss flow has disjoint events $E_k$ on which both rates interpolate and

$$
\mathbb E[(XD_m(\infty))_+\,\mathbf{1}_{\cup_k E_k}]=+\infty .
$$

The same conclusion holds for ordinary independent Gaussian initialization at every sufficiently large multiple of three. Thus no measurable assignment agreeing with these endpoints has a finite first moment. The assertion needs neither convergence on the rest of the sample space nor a claim about the negative part.

To see the scale, take a fixed positive central bump and disjoint positive bands of height $\delta_k=e^{-R_k^4}$ and central slope $\delta_k^3$, with $R_k=10^{k+2}$. A neighborhood of $10x_i^\perp$ excites only grid node $i$ and proves positive definiteness. On $E_k$, each of three equal neuron groups starts near $R_k x_i$ with $|a_j(0)|\le1$. Its other two training features stay zero. For $K=m/3$ neurons at node $i$ and $\alpha_i=\sqrt m\,y_i/K>0$ with $y=(2,1/2,1/2)$, the exact scalar clock gives $a_{j,\tau}(\infty)=\alpha_i/\delta_k+O_m(1)$ and $z_{j,\tau}(\infty)-z_j(0)=\tau\alpha_i^2/2+O_m(\delta_k)$, with $z_j=w_j^\top x_i$. The readout difference across rates is $O_m(\delta_k)$ and the whole trajectory stays in its affine band. The circle mean of one feature has radial derivative at most $-c/R_k^2$ near that band from the central bump, while the current band's derivative is $O(\delta_k)$. The unequal terminal radii therefore give $D_m(\infty)\ge c_m/(\delta_k R_k^2)$. Here $X=1$ under mirroring and $X=1+O_m(\delta_k)>1/2$ on the ordinary events. Their probabilities are at least $c_m e^{-C_mR_k^2}$, so the restricted positive-part integral diverges at each such *fixed width*. [Activation and exact trajectories](smooth_endpoint_counterexample.md) · [Ordinary Gaussian clock](gaussian-proof-audit.md)

The empirical training Gram on these trajectories is diagonal. Its $i$th entry is $(3m)^{-1}\sum_{j\ \mathrm{at}\ i}(\sigma(z_j)^2+\tau\delta_k^6 a_j^2)$, bounded above and below by positive multiples of $\delta_k^2$ for fixed $m$ throughout the flow. Reducing even one nonzero residual coordinate by a factor of two takes time of order $\delta_k^{-2}$. Every positive inverse moment of the optimal trajectory Rayleigh lower bound therefore diverges on these disjoint events. This identifies where the coercive extension fails although the population Gram is positive definite and the parameters reach finite interpolants individually on $E_k$.
