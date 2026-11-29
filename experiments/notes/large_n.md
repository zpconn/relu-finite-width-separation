# Large-grid coefficient for the mirrored boundary model

For the target $y(v)=1+\cos v$, the one-face boundary-layer model predicts a paired shortfall coefficient $\kappa^{\rm face}(N)$ satisfying

$$\frac{\kappa^{\rm face}(N)}{N}=0.539304308606\ldots+O(N^{-2}).$$

The superscript denotes the model in which the unperturbed residual drives each isolated face, the projected first-order shift comes from the hidden gate layer, and initial empirical-kernel fluctuations have already been centered. The calculation below proves the large-$N$ limit for this model. Transferring its coefficient to trained network flow requires a fixed-$N$ remainder theorem. The mirrored simulation gives a slope $0.555$ with interval $[0.510,0.600]$ for a linear fit against $N$ at $m=524288$. The ordinary Gaussian sample uses a different residual and regression weight. [Mirrored estimates](../results/1d/antisymmetric_grid_scaling.csv) · [Gaussian reference](predecessor.md)

## The face projection

Write $v_i=2\pi i/N$ and $x_i=(\cos v_i,\sin v_i)$. The normalized tangent kernel is circulant. Its constant and first cosine eigenvalues $\lambda_{0,N},\lambda_{1,N}$ give the positive deficit $F_i(t)=-r_i(t)=A(t)+B(t)\cos v_i$, where $A=e^{-\lambda_{0,N}t}$ and $B=e^{-\lambda_{1,N}t}$. At either tangential orientation to face $i$, write $s_i=F_i/N$ and $u_i=N^{-1}\sum_{l\ne i} G_lF_l\langle x_i,x_l\rangle$ for the ambient velocity. Normalize the initial distance by $m^{-1/2}\tau|a|$. Denote the signed integrals over this normalized coordinate by

$$D_k(t)=\int_{\mathbb R}\big[g_+^k+g_-^k-2\mathbf 1_{\zeta>0}\big]d\zeta,\qquad k=1,2.$$

The branches have velocities $\pm(u_i+s_i g_\pm)$, and share their initial position. Let $U_i=u_i+s_i/2$. In a single neuron, the hidden part of $bQ_N A_t r$ contains the product of two grid sums, one of $G_jx_j$, the other of $r_jG_jx_j$. Only gate $i$ changes in the face model. The two cross terms are $[-Nu_i-r_i/2]D_1$, since $\sum_{l\ne i}G_l\langle x_i,x_l\rangle=-1/2$. The diagonal term is $r_iD_2$. The hidden population row has zero first-order gate coefficient here because its population gradient is parallel to the tangential weight and orthogonal to $x_i$. Thus the combined projected integrand, before its $N^{-2}$ and Gaussian factors, is

$$P_i(t)=-N U_i D_1+F_i(D_1-D_2).$$

The second term keeps the squared Clarke gate at a sliding contact. Gaussian normal density at the face is $1/\sqrt{2\pi}$. Averaging the two readout signs introduces $1/2$ since $D_k$ sums both branches. Combining the hidden learning rate with the boundary thickness gives the multiplier $\tau^2\mathbb E|a|^3/(2\sqrt{2\pi})=\tau^2/\pi$. The two tangent orientations have equal probability. The single-copy model coefficient for $\sqrt m\,N(Y_\tau-Z_\tau)$ is therefore

$$L_{\tau,N}=\frac{b_{\tau,N}\tau^2}{\pi N}\sum_{i=0}^{N-1}\mathbb E_{\rm orientation}\int_0^\infty P_i(t)\,dt.$$

## Exact ambient velocity and crossing history

At the two tangential orientations the active neighbors occur at offsets $\pm 2\pi k/N$, $1\le k\le (N-1)/2$. On those positive offsets the sums of $\cos v$, $\cos^2 v$, and $\cos v\sin v$ are $-1/2$, $(N-2)/4$ and $-\tan(\pi/N)/4$, respectively, by finite geometric sums. Hence, with equiprobable sign,

$$U_i=B C_i,\qquad C_i=\tfrac14\big[\cos v_i\ \pm N^{-1}\tan(\pi/N)\sin v_i\big].$$

The continuous-circle eigenvalues are $\lambda_0=(2+\tau)/\pi^2$ and $\lambda_1=(1+\tau)/8$. Indeed the angle kernel on $0\le v\le\pi$ is $[\sin v+(1+\tau)(\pi-v)\cos v]/(2\pi)$. Its constant and first cosine integrals yield these two numbers. The periodic grid sums have $O(N^{-2})$ error because the even periodic kernel and its cosine product are continuous and piecewise smooth with derivatives of bounded variation. For example, integration by parts twice in the Fourier coefficient, using the distributional second derivative which is a finite measure, gives $O((1+|k|)^{-2})$, and summing the aliases gives the grid estimate. It also gives $b_{\tau,N}=\lambda_0/\lambda_{0,N}=1+O(N^{-2})$.

For $\tau=1/2,1,2$, $\lambda_0>\lambda_1>0$, so $0<A/B\le1$ for all sufficiently large $N$. Set $c_i=\cos v_i$ and $M_i=\max(|c_i|,|1+c_i|)$. If $|C_i|>M_i/(2N)$, both one-sided velocities $u_i$ and $u_i+s_i$ have the same time-invariant sign. Each traversing trajectory crosses at most once. For $C_i>0$ the positive branch imports initial negative points of length $\int_0^t u_i$, and the negative branch exports initial positive points of length $\int_0^t(u_i+s_i)$. For $C_i<0$ the roles reverse. It follows that $D_1=D_2=-\operatorname{sgn}(C_i)\int_0^t F_i/N$ on these faces, including when the self-kick changes sign. Thus their exact time integral is

$$\int_0^\infty P_i\,dt=|C_i|\left[\frac{1}{\lambda_{1,N}(\lambda_{0,N}+\lambda_{1,N})}+\frac{c_i}{2\lambda_{1,N}^2}\right].$$

## Exceptional faces and the limit

Every remaining index satisfies $|\cos v_i|\le C/N$ for a fixed $C$, which leaves $O(1)$ grid indices near the two simple zeros of the cosine. Here both velocity magnitudes are at most $V_i B$ with $V_i=|C_i|+M_i/(2N)=O(N^{-1})$. Only initial positions in $[-W,W]$, $W=V_i\int_0^t B$, can change gates. Therefore $|D_1|\le4W$ and $0\le D_1-D_2\le W$ uniformly over measurable sliding choices, since $0\le g(1-g)\le1/4$. In particular

$$\int_0^\infty |P_i|\,dt\le(4N|C_i|+M_i)\frac{V_i}{2\lambda_{1,N}^2}=O(N^{-1}).$$

The sum of their contributions to $L_{\tau,N}$ is $O(N^{-2})$. Extending the exact expression from the regular faces over these exceptional indices also costs $O(N^{-2})$. Replacing $|C_i|$ by $|c_i|/4$ incurs a uniform $O(N^{-2})$ error. The periodic grid means of $|\cos v|$ and $|\cos v|\cos v$ converge respectively to $2/\pi$ and zero, with the same $O(N^{-2})$ quadrature bound. This proves

$$L_{\tau,N}=\frac{\tau^2}{2\pi^2\lambda_1(\lambda_0+\lambda_1)}+O(N^{-2}).$$

The limits at $\tau=1/2,1,2$ are $0.153237301080$, $0.365804513574$, and $0.692541609687$. The paired shortfall has sign fast shift minus slow shift, hence $\kappa^{\rm face}(N)/N=L_{2,N}-L_{1/2,N}$. As a numerical check independent of tracking any sliding event, summing the exact regular-face terms and bounding all remaining faces gives $[0.53746,0.54065]$ at $N=127$ and $[0.539297,0.539310]$ at $N=2047$. The table evaluates the real-arithmetic bounds in float64. Run `python large_n.py` from the `experiments/` directory to reproduce it. [Calculations](../large_n.py) · [Finite-grid intervals](../results/large-n-bounds.csv)

## Constant target

For $y=1$, $U_i=0$, $s_i=A/N>0$. The positive branch repels and the negative branch attracts. On the latter, initial intervals of length $\int_0^t s_i/2$ from each side reach zero with gate $1/2$. Their linear defect vanishes, and $D_1-D_2=\int_0^t s_i/4$. Consequently the single-copy face coefficient for $\sqrt m\,N^2(Y_\tau-Z_\tau)$ is exactly $b_{\tau,N}\tau^2/(8\pi\lambda_{0,N}^2)$. The paired coefficient tends to $0.813914762858$ with increasing $N$. The constant target retains a root-width single-copy term while removing the contribution proportional to $N$.

## Width and grid limits

A positive slope in $\kappa^{\rm face}(N)$ concerns sequential limits. Even establishing $S_m(N)=\kappa(N)/\sqrt m+o_N(m^{-1/2})$ at each fixed $N$ leaves open what happens at $m\asymp N^2$. For example the multiplier $1-\exp[-(m/N^2-1)^2]$ applied to $\kappa(N)/\sqrt m$ preserves its fixed-$N$ leading coefficient and makes the shortfall zero along $m=N^2$. Controlling the model reduction and its remainder on a jointly growing domain is essential for a sharp threshold. A uniform expansion restricted to $m\gg N^2$ alone cannot rule out good approximation on the excluded critical sequences.

## Effective positivity bound

The following explicit estimates cover every odd $N\ge101$ and both paired rates. All constant bounds here use continuous angles in radians. A periodic function whose second distributional derivative has total variation $T$ has grid-average error at most $\pi T/(6N^2)$ by the Fourier alias bound. On $(0,\pi)$ the angle kernel has $|K|<2$, $|K'|<2$, and $|K''|<3$. The total size of the derivative jumps at the two reflection points is at most $2\tau/\pi<2$. Applying the product rule to $K\cos$ gives $T\le18\pi+2<59$ for both kernel integrands. Their eigenvalue errors are at most $32/N^2$. Hence $\lambda_{1,N},\lambda_1>0.18$, $\lambda_{0,N},\lambda_0>0.24$ and $\lambda_{0,N}>\lambda_{1,N}$, the last inequality using their explicit continuum separation. We have $b\le1.02$ and $|b-1|\le134/N^2$.

There are at most six exceptional nodes per orientation. Indeed $|C_i|\le 1/N$ implies $|c_i|\le 4.1/N$. The two angular intervals where this holds have total length $4\arcsin(4.1/N)$ and hence contain at most $2+2N\arcsin(4.1/N)/\pi<6$ grid points. On each exceptional face $V_i\le 2/N$ and $M_i\le 2$. Its exact contribution has magnitude at most $6/(0.18^2 N)$. Extending the regular expression there costs at most another $30/N$ because $H_N=1/[\lambda_{1,N}(\lambda_{0,N}+\lambda_{1,N})]\le14$ and $J_N=1/(2\lambda_{1,N}^2)\le16$. On summing and dividing by $N$, the total exceptional-face error is at most $1,300/N^2$. Replacing $|C_i|$ everywhere by $|c_i|/4$ costs at most $30/N^2$ since $\tan(\pi/N)\le4/N$.

For the functions $|\cos v|$ and $|\cos v|\cos v$ the total variations of the second distributional derivative are at most $2\pi+4$ and $4\pi$, so the two quadrature errors are each bounded by $7/N^2$. Replacing discrete angle means therefore costs at most $53/N^2$. The partial derivatives of $H=1/[\lambda_1(\lambda_0+\lambda_1)]$ have absolute values at most 32 and 106 throughout the segment joining the grid eigenvalues to their limits. It follows that $|H_N-H|<4500/N^2$. Incorporating the continuous angular mean $1/(2\pi)$ gives a total coefficient error, before the factor $b\tau^2/\pi$, below $2110/N^2$. After restoring $b$ and using $H<14$, we get

$$ |L_{\tau,N}-L_{\tau,\infty}|\le900\tau^2/N^2,\qquad \kappa^{\rm face}(N)/N>0.5393-3825/N^2>0.$$

For the remaining odd grids $7\le N\le99$, 192-bit Arb ball arithmetic certifies $\kappa^{\rm face}(N)/N>0.11684$ on every grid. Each face with a certified strict regularity inequality contributes its exact regular integral. Every other face receives the absolute bound above, including any face whose status cannot be decided at the selected precision. Running `python large_n_certificate.py` with `python-flint` reproduces the certificate. Grids 3 and 5 use the separate transport enclosure below. [Small-grid certificate](../large_n_certificate.py)

## Certified transport for grids 3 and 5

The initial label $z$ and terminal positions $Z_+(z),Z_-(z)$ give an endpoint representation. Let $d_0=\int_0^\infty u_i(t)dt$, $d_1=\int_0^\infty (u_i+s_i)(t)dt$, and take any $L$ exceeding $\int_0^\infty\max(|u_i|,|u_i+s_i|)dt$. Then

$$\frac1N\int_0^\infty P_i(t)dt=L(d_1-d_0)-\tfrac12\int_{-L}^{L}(|Z_+(z)|-|Z_-(z)|)dz.$$

Indeed the derivative of $|Z_+(z,t)|-|Z_-(z,t)|$ is the sum over branches of $(2g-1)(u_i+s_i g)$ almost everywhere, using zero normal velocity during sliding. Subtract the two unperturbed terms with $g=\mathbf 1_{z>0}$, integrate in time, and use $P_i/N=(s_i/2-u_i)D_1-s_i D_2$. Outside $[-L,L]$ no label reaches a face. This identity applies even when mass reaches a repelling face with several admissible releases.

The certificate changes time to $v=1-\exp[-\min(\lambda_{0,N},\lambda_{1,N})t]\in[0,1]$. Each branch's left and right velocities in this clock are a constant plus a scalar multiple of $(1-v)^p$, $p>0$. Their extrema on any slab occur at endpoints. The program computes enclosing lower and upper constant velocities on 1,024 slabs with 160-bit Arb ball arithmetic, then rounds displacements outward to an integer lattice of spacing $2^{-28}$. Parallel arrays enclose every label in each spatial bin of width $2^{-10}$.

For justification of the comparison step, consider a slab of unit length and lower bounds $d_-,d_+$ on the two side velocities. Starting at a lower endpoint $z<0$, the lower envelope is $z+d_-$ if that stays negative. If $d_->0$ and $z+d_->0$, even the slowest allowed motion must hit zero by $-z/d_-$. When $d_+>0$ it must then move right at least $d_+(1+z/d_-)$, and when $d_+\le0$ it stays bounded below by zero because the left velocity is positive. Starting at $z>0$, until the first possible contact the lower bound is $z+d_+$. If $d_+<0$ and $z+d_+<0$, contact cannot occur before $-z/d_+$, giving a lower endpoint of $\min(d_-,0)(1+z/d_+)$. If the trajectory enters the other side earlier than a comparison starting on the left, or later than one starting on the right, these lower bounds still hold. At $z=0$ the minimal release uses $d_-$ if it is negative, $d_+$ if both velocities are strictly positive, and zero otherwise. The lower endpoint maps are nondecreasing in their initial coordinate, with a possible upward jump at a repeller. Reflection gives the upper endpoint rule. These arguments bound the full family of measurable releases on every slab. The integer implementation rounds each crossed-face endpoint outward and checks for overflow at each product and sum. Integrating the interval range of each terminal absolute value over each initial bin gives an enclosure of the displayed endpoint functional.

The normalized paired coefficients lie in $[0.41942,0.45023]$ at $N=3$ and $[0.46552,0.50620]$ at $N=5$. These bounds certify positivity under every allowable release in this model. Together with the bounds for larger grids, they cover every odd $N\ge3$. They allow distinct positive coefficients for distinct release conventions. Run `python large_n_small_faces.py` with NumPy and `python-flint` to reproduce the small-grid enclosures. [Transport certificate](../large_n_small_faces.py) · [Outward-rounded bounds](../results/large-n-small-certificate.csv)
