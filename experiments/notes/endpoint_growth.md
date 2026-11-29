# Endpoint growth with explicit grid dependence

For the ReLU flow on the odd regular circle grid with $y_i=1+\cos(2\pi i/N)$ and $\tau\in\{1/2,2\}$, there is an absolute $C$ such that every Clarke trajectory satisfies

$$
 \int_0^\infty\|\dot\theta\|dt
 \le e^{C N^2\log(2N)}(1+m+\|\theta(0)\|)^{14},\qquad
 |Y(\infty)|\le e^{C N^2\log(2N)}(1+m+\|\theta(0)\|)^{28}.
$$

The bound uses normalized coordinates $(a,v=w/\sqrt\tau)$, the Euclidean norm on the parameter vector, and the empirical squared loss $L=\|r\|^2/(2N)$ with $r=f-y$. This gives quantitative control over the rare initializations omitted from a growing-grid calculation. The proof below uses the tangent-space equations derived from the Clarke inclusion. [Tangent equations and energy identity](endpoint_integrability.md)

## A finite set of loss levels

Write $g$ for one of the $G\le4N+1$ hidden sign strata (open sectors, rays and the origin). Write $b_j=U_g^\top v_j$ in an orthonormal tangent basis, $B_g=\sqrt\tau\operatorname{diag}(1_{g>0})XU_g$ and $h_g=B_g^\top r/N$. At almost every time,

$$
 \dot a_j=-b_j^\top h_g/\sqrt m,\quad
 U_g^\top\dot v_j=-a_jh_g/\sqrt m,\quad
 \dot v_j\in\operatorname{im}U_g,\quad
 -\dot L=\nu^2,\quad \nu=\|\dot\theta\|.
$$

Let $A_g=(\sum_{j\in g} a_j^2)^{1/2}$, and $f_g=B_g\sum_{j\in g}a_j b_j/\sqrt m$. Summing the equations within each stratum gives

$$
  \sum_g A_g^2\|h_g\|^2\le m\nu^2,\qquad
  |\langle r,f_g\rangle|=N\left|\sum_{j\in g}a_j\dot a_j\right|\le N A_g\nu.
$$

By balance $a_j^2-\|v_j\|^2=d_j$, if $A_g\le1$ then $\|b_j\|\le\sqrt{1+D}$ for $D=\max_j|d_j|\le\|\theta(0)\|^2$. Hence $\|f_g\|\le B\sqrt{1+D}\,A_g$, $B=\max(1,\max_g\|B_g\|_{op})$, by Cauchy–Schwarz and $\#\{j\in g\}\le m$.

Let $S$ range over all sums of images of subsets of $B_g$. For every nonzero $S$ in this list choose a linearly independent selection of columns from the represented strata, spanning $S$. In the estimates take $s>0$ as the minimum of 1 and the smallest singular values of *all* full-column-rank submatrices so obtained, allowing all choices of representing subsets. Set $r_S=-P_{S^\perp}y$. Let $\gamma$ be the minimum of 1 and the nonzero numbers $\|B_g^\top r_S\|$ over all $g,S$. Use $\mathcal C=\{0\}\cup\{\|r_S\|^2/(2N)\}$ as a set of levels and $E=1+m+\|\theta(0)\|$.

## Estimates at small speed

For $0<\nu<1$ sort the numbers $\log A_g/\log\nu$ for nonzero $A_g$ that fall in $[1/4,3/8]$. Among the gaps, including the two ends of the interval, choose one with endpoints $p_-,p_+$ and length at least $d=1/[8(G+1)]$. There is no such exponent strictly between these endpoints. Call a stratum strong if $A_g\ge\nu^{p_-}$. Every other stratum is weak and has $A_g\le\nu^{p_+}$.

Use $S$ spanned by the strong strata and abbreviate $r_*=r_S$, $e=r-r_*$, $f_W=\sum_{g\ \mathrm{weak}} f_g$. The strong outputs belong to $S$. The singular-value bound, the first instantaneous equation above, and the weak-group size bound imply

$$
 \|P_Sr\|\le A\nu^{1-p_-},\qquad \|f_W\|\le F\nu^{p_+},\qquad
 e=P_Sr+P_{S^\perp}f_W,\qquad
 \|e\|\le(A+F)\nu^{p_+},
$$

where $A=N\sqrt m/s$, $F=GB\sqrt{1+D}$. For $S=0$ the first inequality holds with zero left side.

Split the weak strata into those with $B_g^\top r_*=0$ and the remaining set $J$. If

$$
 \nu\le \nu_0=\min\bigl(1,[\gamma/(2B(A+F))]^4\bigr),
$$

then every $g\in J$ has $\|B_g^\top r\|\ge\gamma/2$ since $p_+\ge1/4$. For these strata $A_g\le 2N\sqrt m\nu/\gamma$, so

$$
 \|f_J\|\le H\nu,\qquad |\langle r,f_J\rangle|\le H'\nu^2,
 \qquad H=2NF\sqrt m/\gamma,\quad H'=2N^2G\sqrt m/\gamma .
$$

For the remaining weak groups, $r_*$ is perpendicular to $f_g$, so $|\langle e,f_W-f_J\rangle|\le NG\nu^{1+p_+}$. Expanding $\|e\|^2$ by its orthogonal decomposition gives the decisive extra power of speed:

$$
\begin{aligned}
 \|e\|^2
 &=\|P_Sr\|^2+\langle e,f_W\rangle-\langle P_Sr,f_W\rangle\\
 &\le A^2\nu^{2(1-p_-)}+NG\nu^{1+p_+}
        +H\nu\|e\|+AF\nu^{1+p_+-p_-}.
\end{aligned}
$$

Each pure power on the right has exponent at least $1+d$. Use $H\nu\|e\|\le(\|e\|^2+H^2\nu^2)/2$ to get $\|e\|^2\le K\nu^{1+d}$ with $K=2(A^2+NG+AF)+H^2$. Also

$$
 |\langle r_*,e\rangle|
 =|\langle r_*,f_J\rangle|
 \le H'\nu^2+H\nu\sqrt K\,\nu^{(1+d)/2}
 \le (H'+H\sqrt K)\nu^{1+d}.
$$

Subtraction of $\|r_*\|^2/(2N)$ from the true loss now bounds $\operatorname{dist}(L,\mathcal C)$ by $[K+2(H'+H\sqrt K)]\nu^{1+d}/(2N)$. At larger speeds use $\operatorname{dist}(L,\mathcal C)\le L(0)\nu_0^{-(1+d)}\nu^{1+d}$. If $\nu=0$, take all groups with $A_g>0$ in $S$. The equations give $P_Sr=0$ and $f\in S$, hence $L\in\mathcal C$.

## Arithmetic and path length

All the geometric constants in $B,s^{-1},\gamma^{-1}$ are at most $K_N=\exp[C N^2\log(2N)]$. To see this, take the standard basis for each sector and $x_i^\perp$ on each ray normal to $x_i$. Every entry of $B_g$ and $y$ belongs to $\mathbb Q(\zeta_{8N})$, whose degree is at most $8N$. Multiplication by a fixed integer, e.g. 16, makes every entry an algebraic integer, and all conjugates of the entries are bounded by an absolute constant. This follows from the root-of-unity expressions for sine, cosine and $\sqrt2$.

For any full-column-rank $N\times j$ matrix $M$ of selected columns, choose $j$ rows forming a nonsingular minor. Its determinant has denominator at most $16^j$ in this algebraic-integer sense. Hadamard bounds each conjugate of the scaled determinant by $\exp[C N\log(2N)]$. Its field norm is a nonzero integer. Hence its absolute value before scaling is at least $K_N^{-1}$. The operator norms of the minor and $M$ are at most $CN$, so the determinant bound gives $\sigma_{\min}(M)\ge K_N^{-1}$ with an enlarged absolute $C$.

For a column $b$ of $B_g$ such that $b^\top P_{S^\perp}y\ne0$, with $M$ a basis matrix for $S$, the product of that scalar with $\det(M^\top M)$ is the determinant of the bordered matrix

$$
  \begin{pmatrix}M^\top M&M^\top y\\b^\top M&b^\top y\end{pmatrix}.
$$

It has size at most $N+1$. Each entry has a fixed algebraic denominator and conjugates of size at most $CN$. The preceding norm argument applies to this nonzero determinant, while $\det(M^\top M)\le\exp[C N\log(2N)]$. Use the empty Gram determinant 1 if $S=0$. This proves the claim for $\gamma$.

Enlarging the absolute constant in $K_N$ at each inequality, we have $A+F\le K_NE$, $H\le K_NE^2$, $H'\le K_NE$, $K\le K_NE^4$ and $\nu_0^{-1}\le K_NE^4$. The elementary bound $\|f(0)\|\le C\sqrt{N/m}\,\|\theta(0)\|^2$ gives $L(0)\le CE^4$ since $|y_i|\le2$. Therefore at all speeds,

$$
 \operatorname{dist}(L,\mathcal C)\le K_NE^9\nu^{1+d}.
$$

Set $q=1/(1+d)<1$. Except on the finite set of levels, the dissipation identity gives $\nu\le (K_NE^9)^q(-\dot L)\operatorname{dist}(L,\mathcal C)^{-q}$. On these levels themselves $\nu=0$ almost everywhere. Integration as in the fixed-grid proof gives

$$
 \int_0^\infty\nu\,dt\le (K_NE^9)^q
 \bigg[L(0)+\frac{2|\mathcal C|}{1-q}\bigg].
$$

Here $|\mathcal C|\le1+2^G$, $1/(1-q)=1+8(G+1)$, and the right side is at most $K_NE^{13}$. Adding the initial norm and using $|Y|\le\sqrt\tau\|\theta\|^2/(2\pi\sqrt m)$ proves the stated conservative exponents.

Under mirrored or i.i.d. Gaussian initialization, for every fixed $p\ge1$ this also gives

$$
 \log\big(1+\mathbb E\sup_{t\ge0}|Y(t)|^p\big)
       \le C_p\big[N^2\log(2N)+\log(2m)\big].
$$

Consequently exceptional sets with $-\log\mathbb P(G^c)$ dominating $N^2\log(2N)+\log(2m)$ contribute $o(m^{-1/2})$ in expectation, even after multiplication by any fixed polynomial in $N,m$ and fixed Gaussian initialization moments. This conclusion only bounds the exceptional-set contribution. The good-event expansion and its growing-grid error still require proof.
