# Origin of the three-node radial logarithm

For the prescribed limiting residual, the circle readout has a logarithmic contribution from initial hidden radii between the displacement scale and one. Its coefficient in the paired root-width-scaled shortfall is **−2.942395817** for the cosine target and **−0.613111317** for the constant target. Direct nonlinear evolution on shrinking radial shells gives −2.942170 and −0.613042. A separate fully coupled Gaussian continuum calculation for the constant target gives −0.613088 from finite-width differences. These measurements use no samples or fits from the finite-network calibration study. Identifying the same subleading coefficient in the stochastic finite-network expectation requires a stronger estimate than the fixed-grid leading-order theorem. [Analytical components](../results-next/n3-radial-log.csv) · [Nonlinear shell test](../results-next/n3-log-shell.csv) · [Nonlinear constant endpoints](../results-next/n3-log-constant-check.csv)

## Bulk and one-face calculations

Put $\epsilon=m^{-1/2}$. On a mirror pair let $A=|a_0|$, $r=\|w_0\|$ and $w_0=r e$ with $e$ uniform on the unit circle. The readouts start at $\pm A$. Let $v_i(t)=(y_i-f_i^*(t))/N$. In an open initial mask put
$$
 B=\tau\int_0^\infty\sum_i g_i^0 v_i(t)x_i\,dt,\quad
 b_r=B\cdot e,\quad b_t=B\cdot e^\perp .
$$
At fixed positive $A$, in the annulus $\epsilon A\ll r\ll A$ the first hidden displacements are $\pm\epsilon A B$. On a mask shared throughout the path, the characteristic equations are linear time-dependent equations for $(a,w)$. Iteration gives the next hidden displacement $O(\epsilon^2r)$ with the same sign in the two branches, followed by $O(\epsilon^3 A)$. The corresponding readout increments start at $O(\epsilon r)$ and $O(\epsilon^2 A)$. These terms have insufficient inverse powers of $r$ to contribute $dr/r$. The odd cubic term of the hidden norm is
$$
 |re+\epsilon A B|-|re-\epsilon A B|
 =2\epsilon A b_r-\frac{\epsilon^3 A^3}{r^2}b_r b_t^2
       +O((\epsilon A)^5/r^4).
$$
Multiplying by the signed initial readout, the mirror/circle factor $1/(2\pi\epsilon)$, $N^2$, and the Gaussian area density $r e^{-r^2/2}dr$ gives
$$
 L_{\rm bulk}=-\frac{3N^2}{2\pi}\,\mathbb E_\phi[b_r b_t^2] .
$$
Here $\mathbb EA^4=3$. Integrating $dr/r$ contributes $\log(1/\epsilon)$ with coefficient one. The variable endpoints proportional to $A$ shift the finite part. This is a term $\epsilon^2\log(1/\epsilon)$ in the circle shift, hence $\epsilon\log(1/\epsilon)$ in its root-width-scaled version.

To correct the reference translation at an oriented face $i$, write $w_0=\rho e_f+\epsilon\tau A\zeta\,x_i$, where $e_f$ is one of the two unit vectors perpendicular to $x_i$ and $\rho>0$. The area element is $\epsilon\tau A\,d\zeta\,d\rho$. Exclude the origin neighborhood comparable to the displacement while computing the logarithmic residue. Only the marked gate can then change. Its force is parallel to $x_i$, so adjusting this gate changes the normal translation and preserves the leading tangential translation. The two true leading normal endpoints in units of $\epsilon\tau A$ are $z_+,z_-$. Their fixed-initial-mask counterparts are $\zeta+U_{g_0},\zeta-U_{g_0}$, where $U_{g_0}=\int (u+s g_0)dt$. The quadratic radial correction in these coordinates is the squared normal coordinate divided by $2\rho$. Subtracting translated norms supplies the excess
$$
 \frac{(\epsilon\tau A)^2}{2\rho}
 \left[z_+^2-z_-^2-4\zeta U_{g_0}\right].
$$
The angular density in this Cartesian calculation is $1/(2\pi)$. Multiplying by the area element, $N^2 A/(2\pi\epsilon)$ and averaging $A^4$ gives
$$
 L_{\rm face}=\frac{3N^2\tau^3}{8\pi^2}
    \sum_{i,e_f}\int_{\mathbb R}
       [z_+^2-z_-^2-4\zeta U_{g_0}]\,d\zeta .
$$
Writing each $z^2$ as $(z-\zeta)^2+2\zeta(z-\zeta)+\zeta^2$ recovers the two face terms in the implementation. Omitting the $2\zeta$ contribution changes even the sign or scale of the resulting contrast. The full square is insensitive to the sign of immediate departure at the symmetric three-node resonance because the two post-switch speeds have identical magnitude. A continuation held on the repelling face has a different endpoint magnitude. The prescribed-drive checks use immediate departure. [Boundary normal endpoint calculation](../n3_radial_log.py) · [Resonance in the finite network](boundary-limit.md)

For constant labels this reduces to elementary integrals. With $\lambda_0$ the initial constant-mode rate, the bulk $B$ points along the sector bisector with length $\tau/[2N\sin(\pi/(2N))\lambda_0]$. Averaging $\cos\phi\sin^2\phi$ across a sector gives $L_{\rm bulk}=-\tau^3/(8\pi^2\lambda_0^3)$. On every oriented face put $k=(2N\lambda_0)^{-1}$. Then $z_+=\operatorname{sgn}(\zeta)(|\zeta|+k)$, $z_-=\operatorname{sgn}(\zeta)(|\zeta|-k)_+$, and the excess is $(k-|\zeta|)_+^2$. Its integral is $2k^3/3$. Summing the $2N$ orientations gives $L_{\rm face}=\tau^3/(16\pi^2\lambda_0^3)$ and
$$
 L_{\rm constant}=-\frac{\tau^3}{16\pi^2\lambda_0^3}.
$$
The separate squared-displacement face integral is $4k^3/3$. It cancels the bulk term exactly, leaving the tangent correction for this target.

## Direct, prescribed-drive shell measurement

The independent test starts actual equal-weight pairs with readouts $\pm1$, hidden radius $\rho$, and continuum azimuth integrated by quadrature. Both readout and hidden weights evolve under the prescribed two-mode residual. Each time step integrates its two exponential modes analytically, then advances the nonlinear parameters under that integrated vector with the C++ event solver, including crossings and attracting-face sliding. The integrated force direction is recomputed on each step. The reference first variation uses the identical quadrature and terminal time. It is
$$
 Y_{\rm linear}=\frac{\rho^2+\tau}{\pi}\,\mathbb E_\phi\left[
     \sum_i[e\cdot x_i]_+\int v_i(t)\,dt\right].
$$
The horizon is $48/\min(\lambda_0,\lambda_1)$. At radius $\rho$, with $\delta=\epsilon/\rho$, the measured residue is $3N^2(Y_\epsilon-Y_{\rm linear})/\delta^2$. This procedure measures the coefficient of the radial density $d\rho/\rho$ without integrating over the shrinking radius. The factor three restores the Gaussian fourth readout moment. It evaluates neither the scalar face endpoints nor their preimages.

| $\epsilon/\rho$ | Mixed paired residue | Constant paired residue |
|---:|---:|---:|
| 0.01 | -2.911599 | -0.604536 |
| 0.0025 | -2.934632 | -0.610945 |
| 0.000625 | -2.940450 | -0.612568 |
| 0.00015625 | -2.941911 | -0.612974 |
| 7.8125e-05 | -2.942170 | -0.613042 |
| Analytical radial residue | −2.942396 | −0.613111 |

The displayed calculation uses $\rho=0.0003$, near-face Gauss order 96 and $h=0.03125(1+t/10)$. The preceding combined refinement, $\rho=0.001$, order 64 and twice that time step, gives −2.942132 and −0.613030 at the smallest ratio. Independent variations of radius, angular order and time step are in the raw table. This validates the local annular contribution for the specified driving path. [Driver](../n3_log_shell.py) · [All shell refinements](../results-next/n3-log-shell.csv)

## Constant target with exact nonlinear feedback

For the symmetric Gaussian continuum trained on constant labels, all grid residuals coincide. The physical trajectory can be parameterized by $U=\int (1-f)\,dt$. Let $Y(U),f(U)$ denote its circle and scalar training outputs under this clock. The interpolating clock $U_\epsilon$ differs from $U_*=1/\lambda_0$ by $O(\epsilon)$, since $f(0)=0$ and $f'(U)=\lambda_0+O(\epsilon)$ uniformly on a fixed interval around these clocks. This bound follows from $O(\epsilon)$ motion and the $O(\epsilon)$ initial gate-tube weight. Use the initial population tangent ratio $p$ for this scalar mode. Exactly,
$$
 (Y-pf)'(U)=q_U-p A_U .
$$
The same tube bound controls $A_U-A_0$, and the circle-row increment is bounded by $\epsilon$ times an integrable Gaussian moment proportional to $R^2+R^3/\|w_0\|$ where $R=|a_0|+\|w_0\|$. Since $q_0=p A_0$, the derivative is uniformly $O(\epsilon)$. Consequently changing the prescribed clock to the interpolating clock costs $O(\epsilon^2)$ in the compensated output. This proves transfer of a fixed-clock logarithmic coefficient to this rotationally symmetric continuum for the same selection. It does not require a second-order expansion of the interpolation time.

The separate numerical check uses the exact nonlinear scalar-clock characteristic solver, integrates the full Gaussian radial range including the origin, and solves for interpolation at every $\epsilon$. Geometrically spaced Gaussian panels resolve the annulus throughout the kick ladder. Write $F(e)=N^2(Y(e)-Z)/e$ for either rate or their paired contrast. The three-width divided difference
$$
 D(e)=-\frac{F(4e)-3F(2e)+2F(e)}{2e\log 2}
$$
eliminates both the unknown leading coefficient and any term proportional to $e$. For $F(e)=\kappa+Le\log(1/e)+Be$ it equals $L$ exactly. The computation uses none of $\kappa,L,B$. At order 48 the mixed-rate difference for constant labels is −0.6124193, −0.6129291, −0.6130637 and −0.6130881 at the successive displayed finest kicks $3.125\times10^{-5},7.8125\times10^{-6},1.953125\times10^{-6},9.765625\times10^{-7}$. At the last stencil, independent orders 16, 32 and 48 give −0.6130868, −0.6130877 and −0.6130881. The analytical value is −0.6131113. [Divided differences and both copies](../results-next/n3-log-constant-check.csv) · [Quadrature and stencil](../n3_log_check.py)

## What is needed for a stochastic finite-network logarithm

The fixed-grid proof controls the expected residual-tracking error to first order. On its common localization event Duhamel gives the stronger integrated-drive estimate
$$
 \int_0^\infty \|r_m-r^*\|\,dt
 \le \lambda_{\min}(A^*)^{-1}\sup_t\|A_t-A^*\|\int_0^\infty\|r_m\|\,dt .
$$
The right side is $O_{L^p}(\epsilon)$ there for every fixed $p$, by empirical moments and the deterministic tube bound. The static term has expected bias $O(\epsilon^2)$ and hence cannot supply an $\epsilon^2\log(1/\epsilon)$ term. The same applies to the weighted contribution of a neuron in two different training-face tubes. These statements leave a quantitative issue at *single* faces.

One sufficient transfer estimate can be stated without assuming independence of trained trajectories. On the same random initial design let $\mathcal D_m[d]$ be terminal circle output minus $p_m$ times terminal training output under a prescribed grid forcing $d$, with $p_m=q_0A_0^{-1}$ on the localization event. Take $d_m=-r_m$ and $d^*=-r^*$. Splitting the exact time integral, the term with drive difference multiplied by $q_t[d_m]-p_m A_t[d_m]$ has expected magnitude $O(\epsilon^2)$ on that event by the integrated-drive bound and Hölder's inequality. A sufficient additional estimate is
$$
 \left|\mathbb E\,1_{G_m}\int_0^\infty
 \left[(q_t[d_m]-q_t[d^*])-p_m(A_t[d_m]-A_t[d^*])\right]d^*(t)\,dt\right|
 =o(\epsilon^2\log(1/\epsilon)).
$$
This expression compares genuinely different gate histories under a common initial draw. The existing proof controls it only to $o(\epsilon)$. In the normalized one-face calculation, the desired improvement is an averaged error $o(\epsilon\log(1/\epsilon))$ after factoring out the leading tube mass. Pointwise Lipschitz dependence of selected gates fails at grazing intersections and after capture. At the three-node resonance the current CLT removes exact simultaneous zeros with probability $1-o(1)$. A delayed branch on a coincident-root event can change the leading projected contribution. A quantitative bound on its expected contribution, or an almost-sure exclusion valid for every finite width in question, is needed at the new scale.

A fixed smooth test on an initial tube has sample-mean fluctuations of order $\sqrt{\epsilon/L}=O(\epsilon^{3/2})$ in the unscaled kernel drift. Those fluctuations center for a deterministic independent drive. In the coupled calculation the common residual uses the same marks. Taking absolute sample errors before averaging could swamp $\epsilon^2\log(1/\epsilon)$. Conditional averaging, a leave-one-pair-out argument, or quantitative stability of the integrated projected observable could recover the needed precision. The leading proof supplies a qualitative compactness limit, with no such rate. In applying the displayed stability estimate one also needs to bound the remainder outside the fixed-drive singular annulus at the proposed scale; a shell computation alone measures its local residue. Thus the sign and magnitude are independently validated as a physical readout term. A proof that this is the total logarithmic coefficient for the stochastic trained-network expectation remains open. [Scope and first-order finite-network expansion](full-network-audit.md)

## Reproduction

Both commands use NumPy and SciPy. The shell test also uses the existing C++17 particle solver.

~~~sh
export OPENBLAS_NUM_THREADS=1
python n3_log_check.py
g++ -std=c++17 -O3 -fPIC -shared nonlinear_particles.cpp -o /tmp/circle-particles.so
python n3_log_shell.py --library /tmp/circle-particles.so
~~~
