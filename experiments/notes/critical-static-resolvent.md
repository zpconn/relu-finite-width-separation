# The empirical kernel resolvent at critical width

At $m/N^2\to c\in(0,\infty)$, the many slow eigenmodes of the initial empirical kernel do not by themselves generate an order-one signed shift in its expected interpolation slope on typical samples. This statement concerns the empirical tangent kernel frozen at initialization. It gives a benchmark for separating the late motion of the actual network from the interpolation correction predicted by a frozen kernel.

Use $A=A^*$ for the population training Gram divided by $N$, $A_0,q_0$ for its empirical training operator and circle row, $p=b_{\tau,N}Q_N$, $e_0=q_0-pA_0$, $Z=py$, $z=A^{-1}y$ and $Z_0=q_0A_0^{-1}y$ on the event that $A_0$ is invertible. The RMS norm of $z$ is bounded because the two target modes have constant-order population eigenvalues. There are initialization events $G_N$ with $\mathbb P(G_N^c)=O_D(m^{-D})$ for any fixed $D$ such that

$$ N^2\mathbb E\!\left[1_{G_N}|Z_0-Z-e_0z|\right]\to0. \tag{1} $$

Here $\mathbb E[e_0 z]=0$ exactly, and $N^2e_0z$ has bounded second moment at fixed $c$. Thus (1) also gives $N^2\mathbb E[1_{G_N}(Z_0-Z)]\to0$. A single realization can retain a linear fluctuation. The theorem takes no inverse on the exceptional set. [Sector Gram concentration and projected row](signed-row-threshold.md)

## Proof

Let $L=m/2$. Work with the real grid RMS inner product and use $^*$ for adjoints in the formulas below. For an initial neuron in open sector $s$, write $U_s v=Q_N[g_i^s x_i v_i]$, $R=\|w\|$, $u=w/R$, $W=|a|+R$ and $H=ww^\top+\tau a^2 I$. Its unnormalized contribution to the empirical operator $A_0$ is $A_j=U_s^*H U_s$. Its projected row $e_j$, represented as a column, is

$$ e_j=U_s^*H (u/\pi-b U_s\mathbf 1). $$

Indeed $w\cdot u/\pi=Q[w\cdot x]_+$ and $Q[1_{w\cdot x>0}x]=u/\pi$. The two members of a pair give the same contributions. Denote by $\bar u$ and $\bar v$ the averages over pairs of

$$ u_j=A^{-1/2}e_j,\qquad v_j=A^{-1/2}(A_j-A)z . $$

Both vectors are mean zero. Since $A\succeq(c'/N)U_s^*U_s$, we have $\|U_s A^{-1/2}\|\le C\sqrt N$ and $\|U_s A^{-1}U_s^*\|\le C N$. The feature quadrature error $\|u/\pi-b U_s\mathbf1\|$ is $O(1/N)$. It follows that $\|u_j\|\le C W^2/\sqrt N$ and $\|v_j\|\le C(1+\sqrt N W^2)$. Furthermore

$$ \sup_{\|h\|=1}\mathbb E\langle h,v_j\rangle^2\le C. $$

For this last bound put $t=A^{-1/2}h$. Atom Cauchy–Schwarz and $\|A_j\|\le C W^2$ give $\mathbb E\langle t,A_j z\rangle^2\le C\mathbb E[W^2\langle t,A_j t\rangle]\le C\langle t,A t\rangle=C$. The weighted atom bound uses independence of the angle from $a,R$ and finite Gaussian moment ratios. [Directional covariance estimate](signed-row-audit.md)

There is extra cancellation on the same-neuron diagonal. Uniformly in the sector,

$$ |\mathbb E\langle u_j,v_j\rangle|\le C/N. \tag{2} $$

Let $u_s$ be the unit vector at the center angle of the sector, $h=\pi/(2N)$, and $v\in[-h,h]$ the signed angular offset, uniform conditional on the sector, $R$ and $a$. The exact grid direction sum is $U_s\mathbf1=u_s/(2N\sin h)$. Since $b=1+O(N^{-2})$, with $t_s$ the perpendicular unit vector,

$$ H(u/\pi-b U_s\mathbf1)=\tau a^2 t_s\sin(v)/\pi+O(W^2/N^2),\qquad
 H=R^2 u_su_s^\top+\tau a^2I+O(R^2/N). $$

The radial term in the first equality is $R^2u\,(1/\pi-b\cos(v)/(2N\sin h))=O(R^2/N^2)$. The leading odd term integrates to zero against the leading matrix in the second equality. Between them sits the fixed matrix $U_s A^{-1}U_s^*$ of norm $O(N)$ and on the right the bounded $U_sz$. Thus the conditional average of $\langle e_j,A^{-1}A_jz\rangle$ is $O(W^4/N)$. The subtracted expectation $\mathbb E\langle e_j,z\rangle$ is zero. This proves (2).

The fixed-population inverse bilinear error is $\langle\bar u,\bar v\rangle=L^{-2}\sum_{j,k}\langle u_j,v_k\rangle$. By (2) the expectation of its diagonal is $O(1/(LN))$. The diagonal standard deviation is $O(L^{-3/2})$ by independence and the individual norm bounds. The off-diagonal terms form a centered sum. In the second moment, only identical or reversed ordered pairs survive, because a label appearing just once has mean zero. For $j\ne k$, the directional covariance bound gives $\mathbb E\langle u_j,v_k\rangle^2\le C\mathbb E\|u_j\|^2\le C/N$. Cauchy–Schwarz bounds the reversed pairs by the same number. Hence

$$ \mathbb E|\langle\bar u,\bar v\rangle|\le C\big((LN)^{-1}+L^{-3/2}+(L\sqrt N)^{-1}\big). $$

It remains to replace the population inverse by the empirical inverse. Sector Bernstein concentration gives an event $G_N$ on which $\|A^{-1/2}(A_0-A)A^{-1/2}\|\le\rho=C_D(\sqrt{N\log(em)/m}+N\log(em)/m)=o(1)$, with the stated failure probability. Algebra gives

$$ Z_0-Z=e_0z-e_0 A_0^{-1}(A_0-A)z. $$

On $G_N$ the second term differs from $\langle\bar u,\bar v\rangle$ by at most $2\rho\|\bar u\|\,\|\bar v\|$. The expectation of the norm product is $O(1/L)$ by independence across pairs, zero means, and $\mathbb E\|u_j\|^2=O(1/N)$, $\mathbb E\|v_j\|^2=O(N)$. Both remainder bounds tend to zero after multiplication by $N^2$ at every fixed positive $c$. Finally $|\langle e_j,z\rangle|\le CW^2/N$ directly from the quadrature row, so the centered empirical mean has standard deviation $O(1/(N\sqrt L))$, as used above.

## Fluctuations of two matched frozen copies

There is an explicit typical-seed check on (1). Write $v$ for the angular offset inside the initial sector and $\psi$ for the sector center angle. Conditional on the sector, $V=Nv$ is uniform on $[-\pi/2,\pi/2]$, independent of $a,R$. The sector centers converge to a uniform circle angle. The first harmonic part of $U_sz$ is $e_0/(4\lambda_{1,N})+O(1/N)$, where $e_0=(1,0)$, by the grid sum of $g_i x_i\cos\theta_i$. Its constant harmonic part is parallel to $u_s$. Therefore the leading one-pair contribution is

$$ N\langle e_j,z\rangle=-\frac{\tau}{4\pi\lambda_{1,N}}a^2 V\sin\psi+O(W^2/N). $$

This variable has mean zero exactly and a uniformly bounded fourth moment. Its limiting variance is $\tau^2/(128\lambda_1^2)$ since $\mathbb E a^4=3$, $\mathbb E V^2=\pi^2/12$, $\mathbb E\sin^2\psi\to1/2$ and $\lambda_1=(1+\tau)/8$. The triangular-array central limit theorem and $N/\sqrt L\to\sqrt{2/c}$ give a centered Gaussian limit for $N^2(Z_0-Z)$ of variance $\tau^2/(64 c\lambda_1^2)$; it suffices to define $Z_0$ arbitrarily on $G_N^c$ for convergence in distribution. In the two rates the same marks multiply different constants. Thus the paired frozen shortfall converges in distribution to a centered Gaussian with **standard deviation $1/(3\sqrt c)$**. At $N=21$, the 32-seed standard deviations of the archived raw frozen shortfalls at ratios 2, 8 and 32 are 0.243, 0.115 and 0.0526. The limiting formula gives 0.236, 0.118 and 0.0589. [Matched critical-width frozen endpoints](../results/threshold-critical.csv)

## Late-time diagnostic

In an actual trajectory take a time $T$ with invertible $A_T$. Write $l_t=q_t-Q_N A_t$ and $p_T^{\mathrm{alias}}=l_T A_T^{-1}$. The exact identity for the subsequent scaled alias change is

$$ A_N(f_\infty)-A_N(f_T)=N^2 p_T^{\mathrm{alias}}(r_\infty-r_T)
      -N^2\int_T^\infty(l_t-p_T^{\mathrm{alias}}A_t)r_t\,dt. $$

It follows from $\dot r=-A_t r$ and $\frac{d}{dt}A_N(f_t)=-N^2l_t r_t$; the improper integrals can equivalently be read as limits of the finite-time identity. At interpolation the first term is the endpoint tail obtained by freezing the observed kernel at $T$. It can be split further by the eigenvectors of $A_T$ and retains its sign mode by mode. The second term measures the additional change caused by subsequent training. Estimate (1) controls the inverse of the *initial* empirical operator on independent samples. After training, the sector masses, within-sector angles and residual are correlated. The proof of (2) at initialization supplies no corresponding conditional reflection for that moving row. [Critical finite-time transfer and tail condition](critical-feedback.md)
