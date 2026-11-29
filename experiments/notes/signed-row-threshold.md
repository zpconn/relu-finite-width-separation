# Sufficient width for recovery of the mirrored interpolation slope

For mirrored Gaussian ReLU networks, the width needed by the present proof of endpoint *accuracy* is smaller than the width needed to identify its first correction. Put $\epsilon=m^{-1/2}$, $\ell=\log(em)$, take odd $N\to\infty$, and use $y_i=1+\cos(2\pi i/N)$ and $\tau\in\{1/2,2\}$. With $Y_\tau=Qf_\tau$, $Z_\tau=b_{\tau,N}$ and an infinite training endpoint, we have

$$
\begin{array}{ll}
m/(N^3\ell)\to\infty &\Longrightarrow\quad N^2(Y_\tau-Z_\tau)\to0\quad\text{in probability},\\[2mm]
m/(N^{7/2}\sqrt{\log(2N)})\to\infty &\Longrightarrow\quad N^2\,\mathbb E|Y_\tau-Z_\tau|\to0.
\end{array} \tag{1}
$$

The first condition also implies convergence in mean absolute value in the same units at the predecessor horizon $H_N$, or at any $C N^2\log(2N)\le T\le m^K$ with sufficiently large $C$ and fixed $K$. The two expectations may be subtracted to recover the paired slope to relative error $o(1)$, since its population benchmark $c_N$ tends to a positive constant and the mirrored initial deficit is one. The bounds hold for all measurable compatible Clarke selections. Explicitly $c_N\to\pi^2/40$. The circle kernel’s first derivative jumps by $-\tau/\pi$ at both $0$ and $\pi$. Summing its Fourier aliases on odd grids gives $\lambda_{0,N}=\lambda_0+\tau/(12N^2)+o(N^{-2})$, where $\lambda_0=(2+\tau)/\pi^2$. Substitution into $b=\lambda_0/\lambda_{0,N}$ gives the stated limit. The coefficient $\kappa(N)$ and the behavior at $m\asymp N^2$ require more information. [Coefficient theorem](uniform-width.md) · [Critical-scale gate theorem](threshold-critical.md)

## The signed row and residual budget

Use the grid RMS norm and inner product, $A=JJ^\top/N$, $q=J_QJ^\top/N$, $p=b_{\tau,N}Q_N$, and $r=f|_{\mathrm{grid}}-y$. A star denotes population initialization, a subscript zero empirical initialization. The exact projection identity for the mirrored network is

$$ Y(T)-Z=p r(T)-\int_0^T (q_t-pA_t)r(t)\,dt. \tag{2} $$

For one initial neuron let $h_i=[w\cdot x_i]_+$, $g_i=1_{w\cdot x_i>0}$, $R=|a|+\|w\|$, and $u=w/\|w\|$. Its contribution to the projected row, as a row acting by the grid mean, has $i$th coefficient

$$ (Qh-b Q_Nh)h_i+\tau a^2\big(u/\pi-b Q_N[g x]\big)\cdot x_i\,g_i. $$

The uniform circle trapezoid errors are $O(\|w\|/N^2)$ for $h$ and $O(1/N)$ for $gx$. The first follows by summing Fourier aliases of the rotated half-wave cosine, whose derivative has bounded variation. The second follows by the bounded variation of each semicircle component. Also $b=1+O(N^{-2})$. The row has population mean zero since $q^*=pA^*$. Each of its empirical coordinates is a centered average of $m/2$ independent pairs with envelope $CR^2/N$. Bernstein's inequality gives $\|q_0-pA_0\|\le C_D\epsilon\sqrt\ell/N$ outside an event of probability $O_D(m^{-D})$. [Circle eigenvalues and normalization](large_n.md)

A residual budget $\int_0^t\|r\|\le B$ bounds every neuron displacement by $C_B\epsilon R$, uniformly in time, for fixed $B$. A gate at $i$ can differ from its initial value only in $E_i=\{|w\cdot x_i|\le C_B\epsilon R\}$. Enlarge the constant to cover the projection of $w$ onto that face and the surrogate displacements below. We prove on an initialization event of probability $1-O_D(m^{-D})$ that, throughout this provisional budget,

$$
 \|A_t-A_0\|+\|(q_t-pA_t)-(q_0-pA_0)\|\le C_{B,D}\,d,
 \qquad d=\epsilon N^{-1/2}+N\epsilon^2\ell+\sqrt{\epsilon\ell/m}+\ell^2/m. \tag{3}
$$

The absolute-value bound for individual changed gates gives $O(\epsilon)$ instead. The improvement in (3) uses both members of each actual trained pair and allows the residual to depend on the entire sample.

## A uniform signed gate estimate

Fix node $i$ and one sign of the initial tangential coordinate of $w$ on its face. Write $n=w\cdot x_i$. At the orthogonal projection, the gates $g_j^s$, $j\ne i$, depend only on this sign $s$ for an odd grid. In $E_i$ outside all the other enlarged tubes, every one of these gates agrees with $g_j^s$ along both trajectories. This follows by joining the initial vector to its projection and to its possible positions, all within $C_B\epsilon R$ of the initial vector. In that tube the two actual normal coordinates satisfy

$$ n_\pm(t)=n\pm\epsilon a V_{i,s}(t)+e_\pm(t),\qquad
 V_{i,s}(t)=-\tau Q_N\!\left[1_{j\ne i}g_j^s(x_j\cdot x_i)\int_0^t r_j(v)\,dv\right],\qquad
 |e_\pm(t)|\le C_B\epsilon R(\epsilon+N^{-1/2}). \tag{4} $$

Indeed $|V_{i,s}|\le C_B$, updating $a$ in the velocity costs $O_B(\epsilon^2 R)$, and the dropped node costs at most $\epsilon\tau |a|\int |r_i|/N\le C_B\epsilon R/\sqrt N$. At contacts the gate remains in $[0,1]$, so the same estimate applies on sticking intervals and following any departure. No monotonicity of either trajectory is needed.

For fixed $v$ the two-gate surrogate defect

$$ H(n,a,v)=1_{n+\epsilon a v>0}+1_{n-\epsilon a v>0}-2\,1_{n>0} $$

is odd in $n$ away from its thresholds. Its mean weighted by $a^2$ and the orientation indicator is exactly zero. The independent normal coordinate is symmetric even after conditioning on $a$ and the tangential coordinate. The surrogate has support in $E_i$ for all $|v|\le C_B$. With probability $1-O_D(m^{-D})$ its weighted empirical mean has absolute value at most $C_{B,D}(\sqrt{\epsilon\ell/m}+\ell^2/m)$, **uniformly** in $i,s,v$. The same bound, plus the mean $O_B(\epsilon(\epsilon+N^{-1/2}))$, bounds the empirical $a^2$ mass in either uncertainty strip $|n\pm\epsilon av|\le C_B\epsilon R(\epsilon+N^{-1/2})$. To verify uniformity, mesh $[-C_B,C_B]$ at spacing $1/m$, adding $\epsilon |a|/m$ to each strip width. Conditional Gaussian integration gives the strip mean bound by absorbing the $|n|$ in $R$ into the left after centering at $\mp\epsilon av$. For both estimators the second moment is $O_B(\epsilon)$ by the single-tube Gaussian bound. Truncating at $R\le C_D\sqrt\ell$ then applying Bernstein over the polynomial-size mesh and the nodes gives the stated deviations. The truncation tails cost any prescribed inverse power of $m$. This uniform event permits insertion of the random scalar $V_{i,s}(t)$ for every time and solution.

For $N\epsilon$ small, the expected $R^k$ mass of $E_i\cap\bigcup_{j\ne i}E_j$ is $O_{B,k}(N\epsilon^2\log(2N))$ for each fixed $i$. Indeed each pair of tubes costs $O_{B,k}(\epsilon^2/|\sin(2\pi (i-j)/N)|)$ by integration in the two normal coordinates. On the intersection $\|w\|\le C_B N\epsilon |a|$ so that the Gaussian moments cost a constant. Summing over the second node gives the assertion. For the $R^2$ weight the simultaneous empirical bound is $O_{B,D}(N\epsilon^2\ell+\ell^2/m)$. In general a nonnegative envelope bounded by $CR^2$ with mean $\mu$ has empirical average $O_D(\mu+\ell^2/m)$ at polynomial failure probability: truncate as above and use variance at most $C_D\ell\mu$ for the truncated variable.

In a hidden Gram entry $(i,j)$ freeze the readout square at $a^2$. For $i\ne j$, an isolated changed gate at $i$ is multiplied by the fixed other gate $g_j^s$ and $x_i\cdot x_j$. Insert $H(n,a,V_{i,s})$, bounding the discrepancy by the two uncertainty strips and intersecting tubes just estimated. Include the symmetric contribution for changes at $j$. For $i=j$, a gate and its square coincide away from zero; all possible disagreements at zero are already in the strips or intersecting tubes. This proves the stated signed bound for the pure gate change in every entry.

For completeness, the remaining changes in both the Gram and population row have empirical size $O_{B,D}(N\epsilon^2\ell+\ell^2/m)$. Away from $U=\bigcup_i E_i$ the masks stay fixed. Integrating the equations once with the common actual residual gives opposite first-order hidden displacements and equal first-order readout displacements; the errors are $O_B(\epsilon^2 R)$. The first variations in the paired smooth kernel entries therefore cancel. For the continuous population row its hidden factor is $[w\cdot x_i]_+/(\pi\|w\|)$ and its readout factor is $\|w\|[w\cdot x_i]_+/\pi$. Outside $\|w\|\le 2C_B\epsilon R$ the second-order envelope on $U^c$ is $C_B\epsilon^2(R^2+R^3/\|w\|+R^4/\|w\|^2)$, of truncated mean $O_B(\epsilon^2\ell)$. On $U$, after extracting the pure hidden Gram gate changes, the remaining first-order envelope is $C_B\epsilon(R^2+R^3/\|w\|)$. Its mean restricted to $U$ is $O_B(N\epsilon^2\ell)$ because the conditional angular fraction is at most $\min(1,C_B N\epsilon R/\|w\|)$. The excluded small-radius region has weighted mass $O_B(\epsilon^2)$ and uses the direct $CR^2$ bound. Each envelope can also be clipped at $C_B R^2$, hence the preceding empirical bound applies. A maximum unnormalized entry bounds the RMS operator and row norms after the grid mean. These estimates prove (3). [Radial and tube estimates](uniform-width.md)

## Closing the residual budget

An initial concentration estimate in the geometry of the population Gram avoids paying its full inverse gap on sampling noise. For each of the $2N$ mask sectors $s$, put $V_s(z)=Q_N[z_i g_i^s x_i]$. The initial Gram quadratic form is exactly $\sum_s V_s(z)^\top M_s V_s(z)$, where $M_s$ is the average over the independent pairs of $1_s(ww^\top+\tau a^2 I)$. Its expectation satisfies $c I/N\preceq\mathbb E M_s\preceq C I/N$. The sector is selected by the uniform initial angle independently of $a,\|w\|$. Entry moments of each summand of order $k\ge2$ are bounded in absolute $k$th moment by $C^k k!/N$. Bernstein's inequality over the sectors gives the relative quadratic-form estimate

$$ -\rho A^*\preceq A_0-A^*\preceq\rho A^*,\qquad
 \rho=C_D\{\sqrt{N\ell/m}+N\ell/m\}. $$

The hidden sector differences give $A^*\succeq\tau I/(4N^2)$, and the two modes of $y$ have eigenvalues bounded below by an absolute constant. Hence $r^*(t)=-e^{-tA^*}y$ has bounded $L^1$ RMS norm. For $r_0^{\mathrm{lin}}(t)=-e^{-t A_0}y$, Duhamel gives

$$ \int_0^\infty\|r_0^{\mathrm{lin}}-r^*\|\le C N\rho. $$

Indeed $\|A_0^{-1/2}(A_0-A^*)(A^*)^{-1/2}\|\le C\rho$ and $\int_0^\infty \|A_0^{1/2}e^{-t A_0}\|dt\le CN$. The latter follows from $\sqrt x e^{-tx}\le C t^{-1/2}e^{-ct/N^2}$ on the spectrum. The remaining convolution input $(A^*)^{1/2}r^*$ has bounded integral. If $m/(N^3\ell)\to\infty$, then $N\rho=o(1)$ and $N^2d=o(1)$.

Choose a fixed budget $B>2+2\sup_N\int\|r^*\|$. On its provisional interval a second Duhamel estimate gives $\int_0^t\|r-r_0^{\mathrm{lin}}\|\le C N^2 d\int_0^t\|r\|$. This rules out reaching $B$ and proves (3) to infinity. The gap of $A_t$ is at least $\tau/(8N^2)$ for all sufficiently large $N$. Consequently $p r(T)$ vanishes at infinity, and $N^2p r(T)=o(1)$ for the stated horizons, including $H_N$ since its worst-rate damping exponent is at least $7\pi^2/16>2$. On the fine event (2) now gives the explicit bound

$$ N^2 |Y(T)-Z|\le N^2|p r(T)|+C_{B,D}\big(N\epsilon\sqrt\ell+N^2 d\big). \tag{5} $$

At polynomial horizons the energy inequality bounds $|Y(T)|$ by $C(\sum_jR_j^2+T)/\sqrt m$, so the fine failure probability also gives the asserted expectation. [Gap, rate estimates and predecessor horizon](uniform-width.md)

## Removing rare endpoints at infinite time

The all-path moment bound is $(1+m)^{K_0}\exp(C_0N^2\log(2N))$ for $\mathbb E|Y(\infty)|^2$. A coarse event with exponentially small failure is needed to use it. The following construction is independent of the finer signed estimate. [Endpoint growth proof](endpoint_growth.md)

Set $\nu=N^{-3/4}(\log(2N))^{1/4}$ and $T_0=C\log(2N)$, with $C$ large enough for $\|r^*(T_0)\|\le\nu$. Loss monotonicity gives a deterministic parameter displacement bound $C\epsilon T_0 R$ up to $T_0$ (when $\epsilon T_0=o(1)$). Require each unnormalized initial Gram entry error to be at most $\nu$, the average of $R^2$ to be bounded, and each average of $R^2 1_{|w\cdot x_i|\le C\epsilon T_0R}$ to be at most $\nu$. The tube means are $O(\epsilon T_0)=o(\nu)$. All three use subexponential envelopes with grid-independent constants. Their joint failure probability is at most $C N^2\exp(-c m\nu^2)$. These conditions imply $\sup_{t\le T_0}\|A_t-A^*\|\le C\nu$. The actual propagator is a contraction since $A_t$ is positive semidefinite. Applying Duhamel with input $(A_s-A^*)r^*(s)$ gives $\|r(T_0)\|\le C\nu$ using the bounded reference integral.

Also require $c m/N$ initial neurons in the middle half of **each** open sector with $1\le\|w\|\le2$ and $1\le|a|\le2$. The binomial lower tail across the independent pairs gives failure probability $C N\exp(-c m/N)$. In the normalized Euclidean parameter norm, a displacement of a selected neuron costing less than $c'/N$ leaves it in its original sector with $|a|\ge1/2$. Inside a ball of aggregate radius $L$, at most $C N^2L^2$ selected neurons can exceed this displacement, even if all losses concentrate in one sector. Thus if $N^2 L^2=o(m/N)$, a fixed fraction survives in each sector throughout the ball. The resulting hidden Gram dominates $cN^{-1}\sum_s\|V_s(z)\|^2$ in quadratic form, yielding a uniform gap $g\ge c'/N^2$ by adjacent sector differences.

Take $L=K(\sqrt{T_0}+N\nu)$ with a sufficiently large absolute $K$. The condition on $L$ holds when $m/(N^{7/2}\sqrt{\log(2N)})\to\infty$. The energy identity $-\dot{\mathcal L}=\|\dot\theta\|^2$ in coordinates $(a,w/\sqrt\tau)$ bounds the initial path length by $C\sqrt{T_0}$. Afterwards, while in the ball, $\|\dot\theta\|^2\ge 2g\mathcal L$ for $\mathcal L=\|r\|^2/2$. Integrating $-\dot{\mathcal L}/\sqrt{2g\mathcal L}$ shows that the remaining path length before any exit is at most $C N\|r(T_0)\|\le C N\nu$. The choice of $K$ precludes exit, implies interpolation, and bounds $|Y(\infty)|\le C(\|\theta(0)\|^2+L^2)/\sqrt m$ on this coarse event.

On the coarse event outside the fine one, the last bound and polynomial Gaussian moments make the $N^2$-scaled expectation negligible by choosing $D$ large. On coarse failure, Cauchy–Schwarz with the all-path moment gives an upper bound of the form $N^{C}(1+m)^{C}\exp(C N^2\log(2N)-c m\nu^2)$. This tends to zero under (1)'s second condition, proving the unconditional result.

## Where the bound stops

At width $m\asymp N^2$ the angular width and face spacing have the same order. The per-face discarded intersection term in (3) can then be as large as $N\epsilon^2\log(2N)$ and the two-threshold description need not hold. Even above this scale, (5) multiplies signed-row errors by $N^2$, and the residual bootstrap pays the inverse smallest eigenvalue for *moving* Gram disorder. The continuum relative estimate for the initial Gram does not control how the trained sector masses and sticking faces vary with time. A proof at $m\gg N^2$ must control this transport, its residual feedback and the signed projection at finer scale. For the unconditional expectation there is also a rare-endpoint cost. Optimizing a coarse tolerance $\nu=N^{-s}$ in this proof balances $m\gg N^{5-2s}$ (preserving the gap along the path) against $m\gg N^{2+2s}\log N$ (integrating the exceptional event), giving $s=3/4$. The logarithmic factor in the choice of $\nu$ balances the two requirements as well. The actual signed endpoint at fixed width ratio remains open. A prescribed-residual comparison identifies the signed transfer estimate needed for a lower bound. [Necessity diagnostic](threshold-necessity.md)
