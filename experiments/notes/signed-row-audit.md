# Signed gate concentration and a log-free cubic sufficient width

Use the mirrored live ReLU model, odd regular grid and compatible Clarke selections of the signed-row theorem. Write $\epsilon=m^{-1/2}$, $\ell=\log(em)$ and $\|\cdot\|_N$ for the grid RMS norm. The population endpoint is $Z_\tau=b_{\tau,N}$ for $y_i=1+\cos(2\pi i/N)$. As $N\to\infty$,

$$
\frac{m}{N^3}\longrightarrow\infty
\quad\Longrightarrow\quad
N^2 |Q f_{\tau,\infty}-Z_\tau|\longrightarrow0
\quad\text{in probability}.
$$

The same condition gives convergence in mean absolute value for the predecessor horizon $H_N$ or any $C N^2\log(2N)\le T\le m^K$ with sufficiently large $C$ and fixed $K$. At infinite time the coarse-event argument yields the unconditional mean for $m\ge C_0 N^{7/2}\sqrt{\log(2N)}$ with sufficiently large fixed $C_0$. Each assertion holds separately at both paired rates. [Signed-row theorem, projection identity and residual bootstrap](signed-row-threshold.md)

## Single-face and multi-face estimates

Fix a provisional budget $\int\|r\|_N\le B$. For an initial pair $(a,w),(-a,w)$ write $R=|a|+|w|$, $r_w=|w|$ and $E_i=\{|w\cdot x_i|\le C_B\epsilon R\}$. Enlarge the fixed constant to contain every potential gate change of both neurons. On $E_i$ outside all other tubes, the other gates are fixed by the sign of the tangential coordinate. For any time the two normal coordinates equal $n\pm\epsilon a v+e_\pm$ with the same scalar $|v|\le C_B$ for that node and orientation and $|e_\pm|\le C_B\epsilon R(\epsilon+N^{-1/2})$. The omitted self-force costs $|r_i|/N\le\|r\|_N/\sqrt N$.

For each fixed $v$, the surrogate gate sum minus its initial value is odd under $n\mapsto-n$ away from its thresholds. The independent Gaussian normal is symmetric conditional on $a$ and the tangential coordinate. This centers the surrogate weighted by $a^2$ **before** excluding intersections with other tubes. Its extension to those intersections is charged to their absolute mass. For a $1/m$ mesh in $v$, moving to the closest mesh point adds at most $\epsilon |a|/m$ to the uncertainty strips about $n=\pm\epsilon av$. Fractional Clarke gates at true zeros are covered by these strips. Their mean weighted mass is $O_B(\epsilon(\epsilon+N^{-1/2}))$ by bounded conditional normal density, absorbing the small multiple of $|n|$ in $R$. Variances for both the surrogate and strips are $O_B(\epsilon)$. Bernstein after truncating $R\le C_D\sqrt\ell$ and taking the union over the mesh and nodes costs $C_{B,D}(\sqrt{\epsilon\ell/m}+\ell^2/m)$ with failure $O_D(m^{-D})$. This uniform estimate permits insertion of the actual sample-dependent $v$.

A single rectangle covers all intersections for fixed $i$. On $E_i\cap E_j$ with $i\ne j$, the two normal constraints and $|\sin(\theta_i-\theta_j)|\ge c/N$ imply $r_w\le C_B N\epsilon R$. For $N\epsilon=o(1)$ this gives $r_w\le C'_B N\epsilon |a|$. Thus every such intersection lies in

$$
|w\cdot x_i|\le C'_B\epsilon |a|,\qquad
|w\cdot x_i^\perp|\le C'_B N\epsilon |a|.
$$

Its conditional Gaussian mass is at most $C_B N\epsilon^2 |a|^2$. On the rectangle $R\le C_B |a|$, so every fixed $R^k$-weighted mass is $O_{B,k}(N\epsilon^2)$. For a nonnegative envelope bounded by $C_B R^2$ of mean $\mu$, truncation at $C_D\sqrt{\ell}$ followed by Bernstein bounds the empirical mass by $C_{B,D}(\mu+\ell^2/m)$ with polynomially small failure, uniformly over any polynomial number of envelopes. The truncated variance is at most $C_{B,D}\ell\mu$. This accounts for the overlap without a harmonic sum.

## The rest of the moving Gram and circle row

Let $k=\sum_i\mathbf{1}_{E_i}$ count a neuron's candidate gates. With the same actual residual for both branches, initialize the mask at $g_i^0$. Direct integration gives, simultaneously for every budgeted time,

$$
\begin{aligned}
\Delta a_\pm&=-\epsilon\int Q_N[r_i h_i^0]\,dt+O_B(\epsilon^2R),\\
\Delta w_\pm&=\mp\epsilon\tau a\int Q_N[r_i g_i^0 x_i]\,dt
       +O_B(\epsilon^2 R+\epsilon R\sqrt{k/N}).
\end{aligned}
$$

All displacements are $O_B(\epsilon R)$. The readout error uses Lipschitz continuity of $h$. The hidden error uses the readout displacement and $Q_N[|r_i|\mathbf{1}_{E_i}]\le\|r\|_N\sqrt{k/N}$, including fractional gates. This retains the paired leading displacements even at neurons where a different grid node can cross.

In the hidden Gram entry $(i,j)$ account first for the pure change of $g_i g_j$ weighted by the initial $a^2$ using the signed estimate. Changing $a^2$ in the remainder costs $O_B(\epsilon R^2)$ on $E_i\cup E_j$ and has canceling first variations off that set. The readout Gram factor $h_i h_j$, circle readout factor $r_wh_i/\pi$ and circle hidden factor $a^2h_i/(\pi r_w)$ are smooth on fixed-sign pieces for their own indices when $r_w>0$. For $r_w\ge2C_B\epsilon R$, the remainder in their paired changes is bounded entrywise by

$$
C_B\epsilon^2(R^2+R^3/r_w+R^4/r_w^2)
+C_B\epsilon (R^2+R^3/r_w)
 \big(\sqrt{k/N}+\mathbf{1}_{E_i}+\mathbf{1}_{E_j}\big).
$$

On the same pieces the linear terms at $(a,w)$ and $(-a,w)$ cancel for the displayed leading displacements. The hidden circle factor has first derivatives bounded by $C(R+R^2/r_w)$ and second derivatives by $C(1+R/r_w+R^2/r_w^2)$ along the displacement segment. The other factors satisfy the same bounds. If the factor's own mask may change, use its first-order Lipschitz bound. The envelope may be clipped at $C_B R^2$ since both the full kernel change and the extracted pure gate change have that bound. On the excluded small-radius set this crude bound has mean $O_B(\epsilon^2)$.

The first envelope has truncated mean $O_B(\epsilon^2\ell)$ by the Gaussian radial density, proportional to $r_w e^{-r_w^2/2}$. For each $i$,

$$
\mathbb E[(R^2+R^3/r_w)\mathbf{1}_{E_i}]\le C_B\epsilon\ell.
$$

Indeed, conditional on $|a|,r_w$ the angular fraction is at most $\min(1,C_B\epsilon R/r_w)$. Split the radial integral at a fixed multiple of $\epsilon |a|$ and at one. The part above the lower cutoff costs at most $C_B\epsilon[1+|\log(\epsilon|a|)|](1+|a|)^4$ before averaging in $a$. The same logarithmic integral with the $r_w^{-2}$ term bounds the first envelope. Since $\sqrt{k/N}\le N^{-1/2}\sum_i\mathbf{1}_{E_i}$, its weighted contribution is $O_B(\sqrt N\,\epsilon^2\ell)$. Apply the clipped-envelope bound to each entry.

For $A=JJ^\top/N$, $q=J_QJ^\top/N$, $p=b_{\tau,N}Q_N$, the bound on the changes of $A$ and $q-pA$ in the signed-row theorem therefore holds with

$$
d'=\epsilon N^{-1/2}+N\epsilon^2+\sqrt N\,\epsilon^2\ell
        +\sqrt{\epsilon\ell/m}+\ell^2/m .
$$

The second term is the per-face multiple-tube mass. The third bounds the residual-induced perturbation of the paired displacement. The estimates are uniform in time and in compatible selections within the budget. If $m/N^3\to\infty$ then $N^2d'\to0$. For example $N^{5/2}\ell/m\le m^{-1/6}\ell$ when $N^3\le m$, while the first two terms after scaling are $\sqrt{N^3/m}$ and $N^3/m$.

## Initial residual in the two target modes

Use the RMS Hilbert inner product. Let $A_\xi$ be one positive semidefinite kernel atom as an operator in this norm, so $A_0$ is the average over independent mirrored pairs. For a neuron in sector $s$, its quadratic form at $z$ is bounded by $C R^2 \|V_s(z)\|_2^2$ with $V_s(z)=Q_N[z_i g_i^s x_i]$. The population form dominates $(c/N)\sum_s\|V_s(z)\|_2^2$, and $\|A_\xi\|\le C R^2$. Consequently $A_\xi\preceq C N R^2 A^*$ and

$$
\|(A^*)^{-1/2}A_\xi z\|_N\le C\sqrt N R^2\|z\|_N.
$$

Also $\mathbb E[R^2 A_\xi]\preceq C A^*$. Conditional on the initial angle each form is a sum of a radial square and a readout square times nonnegative angular forms. Multiplication by $R^2$ changes their expectations by fixed Gaussian-moment ratios.

Fix a unit vector $h$ and deterministic $\|z\|_N\le1$. For $u=(A^*)^{-1/2}h$, Cauchy–Schwarz in the atom gives

$$
\mathbb E[\langle u,A_\xi z\rangle_N^2]
\le C\,\mathbb E[R^2\langle u,A_\xi u\rangle_N]\le C.
$$

Truncate at $R\le C_D\sqrt\ell$. The scalar magnitude is then $O_D(\sqrt N\ell)$, and the discarded vector mean is at most $C\sqrt N\,\mathbb E[R^2\mathbf{1}_{R>C_D\sqrt\ell}]$, arbitrarily small in powers of $m$ by choice of $C_D$. Bernstein over a $1/2$-net of size at most $5^N$ bounds

$$
\|(A^*)^{-1/2}(A_0-A^*)z\|_N
 \le C_D\left[\sqrt{(N+\ell)/m}+\sqrt N\,\ell(N+\ell)/m\right]
$$

outside an $O_D(m^{-D})$ event. Apply this only to the constant and first cosine modes. The sector concentration in the signed-row proof also gives $A_0\succeq A^*/2$ with the same confidence when $m/N^3\to\infty$. The population residual $r^*$ is a sum of the two tested modes with scalar amplitudes decaying at a grid-independent exponential rate. In the Duhamel integral for $-e^{-A_0t}y-r^*(t)$ insert $A_0^{1/2}A_0^{-1/2}$. The output factor has time-integrated operator norm at most $CN$, while the input obeys $\|A_0^{-1/2}(A_0-A^*)z\|_N\le\sqrt2\|(A^*)^{-1/2}(A_0-A^*)z\|_N$. The integrated residual error is therefore at most $CN$ times the displayed directional bound. This tends to zero under $m/N^3\to\infty$, including the terms with $\ell$ since $N\le m^{1/3}$.

The fixed residual budget closes by $\int\|r-r_0^{\mathrm{lin}}\|_N\le C N^2 d'\int\|r\|_N$. The initial projected-row bound contributes $O(N\epsilon\sqrt\ell)=o(1)$ in the final $N^2$ units. The high-probability event retains failure $O_D(m^{-D})$ for arbitrary fixed $D$, so the polynomial-horizon all-seed energy estimate also gives the stated mean. This controls each rate separately and leaves the matching $m\gg N^2$ endpoint question open.

## Exceptional endpoints

The independent coarse event uses $\nu=N^{-3/4}\log(2N)^{1/4}$ and $T_0=C\log(2N)$. Through $T_0$, coarse Gram and tube concentration give $\|r(T_0)\|_N\le C\nu$ with failure $C N^2 e^{-c m\nu^2}$. A binomial event supplies $c m/N$ moderately sized interior neurons per sector with failure $CNe^{-cm/N}$. In a ball of aggregate parameter radius $L=C(\sqrt{T_0}+N\nu)$, at most $C N^2L^2$ such neurons can leave their protected interior neighborhoods, since each displacement costs at least $c/N$. Retaining half the anchors in even the worst sector requires $C N^3 L^2\le m$ with a sufficiently large fixed constant. The surviving sector features give a gap $c/N^2$. Energy before $T_0$ and gradient domination thereafter enclose the trajectory in this ball.

Here $N^3L^2\le C(N^3\log(2N)+N^{7/2}\sqrt{\log(2N)})$. The logarithm of the all-seed second endpoint moment is at most $C[N^2\log(2N)+\log(2m)]$. A sufficiently large fixed $C_0$ in $m\ge C_0N^{7/2}\sqrt{\log(2N)}$ leaves an exponential margin $e^{-c' m\nu^2}$ after Cauchy–Schwarz, since $m\nu^2=m N^{-3/2}\sqrt{\log(2N)}$ and $m/N\gg m\nu^2$. This margin dominates $\log(2m)$ uniformly in the indicated width range. On the coarse event outside the fine one the endpoint bound is polynomial in $m,N$ and the initial norm, which absorbs the fine failure $O_D(m^{-D})$. Polynomial fine failure alone would not absorb the unrestricted endpoint moment. [Coarse event](signed-row-threshold.md) · [All-seed growth bound](endpoint_growth.md)
