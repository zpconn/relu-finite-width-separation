# Projecting the mirrored boundary layer by its endpoint displacement

At fixed odd grid size, let $r=y-f$, let $K$ denote the unnormalized population Gram, and write $b=b_{\tau,N}$. The frozen residual is $r(t)=\exp(-tK/N)y$. We compute the coefficient of the one-face boundary model. Exchanging the finite-network, narrow-layer and infinite-time limits requires a separate approximation theorem.

## The projected integrand

Near the oriented normal to $x_i$, write $g$ for its training gate and freeze all other binary gates. On an odd regular grid,
$$\frac1N\sum_{l\ne i}g_l(x_l\cdot x_i)=-\frac1{2N}.$$
Indeed, one of each pair of directions $x_{i+j},x_{i-j}$ is active and their projections on $x_i$ coincide. Their cosine sum is $-1/2$. The normal component of the mean training gate vector is $(g-1/2)/N$. The population gate vector is $w/(\pi\|w\|)$, perpendicular to $x_i$ at the oriented boundary. Changing $g$ affects only the normal component of the training residual force. Therefore the change in the projected derivative of the scaled network mean, per normalized face, is proportional to the change in
$$-(g-1/2)(u+sg).$$
Here $u=N^{-1}\sum_{l\ne i}r_l g_l(x_l\cdot x_i)$ and $s=r_i/N$. In particular the hidden diagonal training term carries $g^2$ at a sliding face. Replacing it by $g$ changes the proposed coefficient.

Take $g_0=\mathbf1_{\zeta>0}$ and normalize velocity by $\tau |a|$. The two branches beginning at $\zeta$ then obey $z'_\pm=\pm(u+sg_\pm)$. For $k=1,2$ let $D_k=\int(g_+^k+g_-^k-2g_0)d\zeta$. Integrating the projected change over both branches gives the signed single-face contribution
$$I=\int_0^\infty[(s/2-u)D_1-sD_2]dt.$$
For the microscopic flow the coordinate change from the unscaled projection supplies $\tau |a|/\sqrt m$. The hidden Gram supplies $\tau a^2$. The per-orientation Gaussian density is $1/(2\sqrt{2\pi})$, the average over the mirrored pair contributes $1/2$ and $E|a|^3=2\sqrt{2/\pi}$. Finally the projection contributes $N^2 b/N$. Thus the model predicts the single-copy coefficient
$$C_{N,\tau}=\frac{b\tau^2 N}{2\pi}\sum_{i,\text{orientation}} I.$$
The paired shortfall uses $C_{N,2}-C_{N,1/2}$.

## An endpoint identity, including sliding

Away from zero, $g-1/2$ is half the derivative of $|z|$ with respect to $z$. An absolutely continuous path has zero velocity almost everywhere on its zero set. Thus $(g_\pm-1/2)z'_\pm=(d/dt)|z_\pm|/2$ almost everywhere, including positive-duration sliding. Subtraction of the initial-mask integrand gives
$$I=\frac12\int_\mathbb R \left[2\operatorname{sgn}(\zeta)\int_0^\infty(u+s g_0)dt - |z_+(\infty)|+|z_-(\infty)|\right]d\zeta.$$
The bracket vanishes outside the maximum travel distance $B=\int_0^\infty\max(|u|,|u+s|)dt$. Bounded integrands on that finite interval justify the time/offset integration exchange because $u,s$ are time-integrable. This identity permits an independent integration in the initial-position coordinate.

For $y=1+\cos u$, write $e_j=\exp(-\lambda_j t)$ with $\lambda_j$ the corresponding eigenvalue of $K/N$. At node angle $\theta$ and either orientation,
$$s=(e_0+\cos\theta\, e_1)/N,\qquad
u+s/2=\tfrac14[\cos\theta\,\pm \tan(\pi/N)\sin\theta/N]e_1.$$
These expressions follow by summing $\cos^2(2\pi j/N)$ and $\sin(2\pi j/N)\cos(2\pi j/N)$ over $j=1,\ldots,(N-1)/2$. Each one-sided velocity has at most one zero. In the compact time coordinate $v=e_1$ its definite integral is a linear combination of the increments of $v$ and $v^{\lambda_0/\lambda_1}$. The solver splits at the zeros, inverts this primitive to locate collisions, and pins a particle at an attracting interface. For the offset quadrature we split at every left and right preimage of zero at a velocity-sign boundary. The independent backward-characteristic integration instead accumulates $D_1,D_2$ directly over time. On 60 grid/rate/target combinations the two coefficient computations agree within $5.7\times10^{-11}$ in absolute value for both release conventions. This precision concerns the numerical integrals. [Forward endpoint solver](../kink_projection.py) · [Independent backward solver](../boundary_transport.py)

### A degeneracy on the three-node grid

Two oriented faces on $N=3$ have $u=-s/2$ exactly and $s=(e_0-e_1/2)/3$. At $\tau=1/4,1/2$ one has $\lambda_0>\lambda_1$, so $s$ changes sign. Material that reached the attracting interface before that time then sits at a repelling interface. Immediate departure to either side gives the same endpoint absolute value, and remaining pinned gives zero endpoint magnitude for that material. Both obey the scalar inclusion. For the primary immediate-release coefficient, the change upon permanent pinning is $-1.89\times10^{-5}$ at $\tau=1/4$ and $-2.07\times10^{-9}$ at $\tau=1/2$. A microscopic selection or limiting selection principle is needed to infer a unique coefficient across all solutions of the finite network. [Both evaluations](../results/kink_projection.csv)

### Perturbations that force immediate release

On one resonant face let $i,l$ be the two equal-label nodes, where $l$ is the other active node. As long as the readout sign and the other training gates remain fixed, the two **exact finite-network normal velocities** are a common signed nonzero factor times $-r_l$ and $2r_i-r_l$. Thus a perturbation that separates the zeros of these two functions produces an interval during which both velocities have the same strict sign. Any trajectory previously pinned to zero must leave it during that interval. When the new repelling regime begins, a particle already in its interior half-line stays on that side until a subsequent velocity reversal. This argument applies to every gate choice during the intervening crossing interval. It uses the exact velocities because the offset displacement accumulated over an $O(m^{-1/2})$ split can be only $O(m^{-1})$ in the *rescaled* coordinate.

More precisely, suppose the two residuals and their almost-everywhere derivatives converge locally uniformly in essential supremum to the common frozen curve $R=e_0-e_1/2$ and its derivative. It has a simple zero $t_*$ with $R'(t_*)<0$. Then $r_l$ and $2r_i-r_l$ each have a unique zero near $t_*$. At the first zero $t_l$, the second expression equals $2(r_i-r_l)(t_l)$. If $t_l=t_*+O_p(m^{-1/2})$ and the rescaled difference $\sqrt m(r_i-r_l)(t_*)$ has a nondegenerate continuous limiting law, the same is true at $t_l$ because $r_i'-r_l'=o_p(1)$ locally. The two zeros are distinct with probability tending to one. Their signed separation is $-2(r_i-r_l)(t_l)/(R'(t_*)+o_p(1))$. Immediate release to either side gives the same limiting absolute endpoint on the symmetric face.

One candidate source of this split is the antisymmetric component of the initial empirical Gram. Reflection of the grid exchanges $i,l$, and $e_i-e_l$ lies in the first eigenspace of the population Gram. In Duhamel's formula the linear initial-Gram contribution of one neuron active only at $i$ is proportional to $(h_i^2+\tau a^2)\int_0^{t_*}\exp[-\lambda_1(t_*-s)]R(s)ds$. The integral is positive, and that sector has positive Gaussian measure; varying the readout gives positive conditional variance. The centered sum of these independent mirrored-pair contributions therefore has a nondegenerate Gaussian limit. Using it for the *actual* residual difference requires controlling the evolving kernel term up to $t_*$, uniformly over the admissible trajectories. Its deterministic reflection-symmetric part cancels in the antisymmetric projection. Finite-time release alone also leaves the infinite-time tail and expectation to control.

## Constant target

Here $s=e_0/N>0$, $u=-s/2$, and $L(t)=\int_0^t s$. The positive branch repels. The negative branch attracts every initial point in $[-L(t)/2,L(t)/2]$ onto the face, where $g=1/2$. Counting the incoming mass from both sides gives $D_1=0$ and $D_2=-L(t)/4$. Consequently $I=L(\infty)^2/8=1/(8N^2\lambda_0^2)$ for each of the $2N$ oriented faces, and
$$C_{N,\tau}=\frac{b\tau^2}{8\pi\lambda_0^2}.$$
Although the active gate measure cancels, its squared gate moment survives on the sliding population. The projected constant-target coefficient stays of order one as $N$ grows.

## Comparison with mirrored simulations

The model predictions below have units $\sqrt m\,S_m$.

| Grid | $1+\cos u$ | Constant |
|---:|---:|---:|
|3|1.30472|0.69317|
|5|2.41451|0.76959|
|7|3.60649|0.79119|
|9|4.69110|0.80014|
|11|5.81887|0.80469|
|15|8.00371|0.80895|

At the largest measured width the prediction divided by $\sqrt m$ lies within all 30 pointwise 95% controlled single-copy intervals for $1+\cos u$ and all six paired intervals for each target. For the constant target seven of 30 single-copy intervals omit the prediction. Those cells are $(N,\tau)=(5,1/4),(9,1/4),(9,1/2),(15,1/4),(15,1/2),(15,1),(15,2)$. The 432-cell archive compares each of the six tested widths to its leading-order prediction, including disagreement. Transport predicts a limit as $m$ grows. A finite-width discrepancy can include a subleading term and integration bias. The matched Monte Carlo intervals have substantially less precision than the independent quadrature check. [Per-cell predictions and simulation intervals](../results/kink_projection_check.csv)

Run the commands from the `experiments/` directory.

```sh
OPENBLAS_NUM_THREADS=1 python3 kink_projection.py
OPENBLAS_NUM_THREADS=1 python3 kink_projection_check.py
```

Both scripts take an optional new output path. The check reads the results of both independent transport solvers and the 1D archive.
