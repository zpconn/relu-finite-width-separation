# Mirrored boundary transport

For the antisymmetric initialization, a scalar boundary-layer model predicts the leading coefficients of both the single-copy population shift and its paired contrast. The table below uses immediate release if an attracting face becomes repelling. The comparison is with the mirrored finite networks at width 524,288. Each observed coefficient is $\sqrt m$ times the variance-reduced shortfall, with a pointwise Student interval across the 24 shared seed families.

| $N$ | Predicted $\kappa$, $1+\cos u$ | Observed (95% interval) | Predicted $\kappa$, constant | Observed (95% interval) |
|---:|---:|---:|---:|---:|
|3|1.304715|1.272 [1.227, 1.317]|0.693173|0.683 [0.668, 0.698]|
|5|2.414513|2.369 [2.275, 2.462]|0.769593|0.755 [0.734, 0.777]|
|7|3.606494|3.485 [3.285, 3.685]|0.791191|0.797 [0.770, 0.823]|
|9|4.691098|4.686 [4.433, 4.940]|0.800141|0.795 [0.772, 0.818]|
|11|5.818871|5.911 [5.556, 6.266]|0.804686|0.821 [0.802, 0.841]|
|15|8.003712|7.869 [7.308, 8.431]|0.808947|0.807 [0.784, 0.831]|

All 30 single-copy predictions for $1+\cos u$ fall in the largest-width intervals. The constant target has coverage in 23 of the 30 single-copy cells. At $m=512$, four of six cosine-target paired intervals and two of six constant-target paired intervals cover the corresponding leading coefficients. An extrapolation that assumes an additional $1/m$ term in the unscaled shift fits $\sqrt m$ times each single-copy or paired shift against $1/\sqrt m$ at the three largest widths. Its seedwise intercept intervals cover all 72 predictions for these two targets. The leading-law comparison at a finite width and this model-dependent extrapolation answer different questions. The natural-initialization regression in the predecessor has a different residual and seed weighting. [Comparison for every cell](../results/boundary_transport_compare.csv) · [Variance reduction and sampling](antisymmetric.md)

## One-dimensional flow and moving mass

Write $R=y-f$ and $R(t)=\exp(-K_\tau t/N)y$ for the population frozen trajectory under mirroring. Here $K_\tau$ is the unnormalized grid Gram matrix. Fix an oriented boundary at node $i$. With $g_l$ the fixed gates at the other nodes, put

$$s=R_i/N,\quad B=N^{-1}\sum_{l\ne i}g_l R_l x_l,\quad u=x_i\cdot B.$$

Use the initial coordinate $\xi=\sqrt m\,(w\cdot x_i)/(\tau|a|)$. To leading order its two readout-sign branches obey $\dot\xi=\delta(u+s g)$ with $\delta\in\{-1,+1\}$. The gate $g$ equals 0 on the negative side and 1 on the positive side. At an attracting face both one-sided velocities point inwards. A trajectory on that face has $g_*=-u/s$ and zero normal velocity.

For a fixed branch, let $L(t)$ and $U(t)$ be the endpoints in initial-coordinate space of the interval mapped onto the interface at time $t$. The ordering of the scalar flow implies that all labels above $U$ are positive at time $t$ and all labels below $L$ are negative. The signed change in open positive-side mass is therefore $-U$. For the uniform initial layer, adding the atom gives the gate moments

$$D_p(t)=\sum_{\delta=\pm1}\big[-U_\delta+(U_\delta-L_\delta)g_*^p\big],\qquad p=1,2.$$

Away from an occupied face the atom term is zero. On an interval with constant one-sided velocities, direct translation gives $D_1=t(|u|-|u+s|)$. The attracting branch, if present, collects mass $t|s|$. Its contribution to $D_1-D_2$ is $t|s|g_*(1-g_*)$. This distinction survives even when $D_1=0$.

For time-dependent velocities, the algorithm locates the zero times of both $u$ and $u+s$. Within each interval the velocities have fixed signs. To find the threshold labels at time $t$, follow $0^-$ and $0^+$ backward from $t$. Away from zero this integrates the appropriate one-sided velocity until either the interval ends or its integral carries the characteristic to zero. During backward attraction it then stays at zero. During backward repulsion the lower and upper inverses depart left and right. During through-flow it leaves on the common downstream side. This procedure accumulates the actual mass on each side, including its history through previous sign changes and releases.

## From the pair to the projected kernel

Take $D_p$ for both sign branches summed as above and widths normalized by the total number of neurons. The Gaussian normal coordinate has density $1/\sqrt{2\pi}$ at zero. Each tangential orientation has conditional probability $1/2$; averaging a pair contributes another $1/2$. The boundary change of variable supplies $\tau|a|$, and the hidden kernel supplies $\tau a²$. Hence the coefficient multiplying each oriented contribution is

$$\frac{\tau² E|a|³}{4\sqrt{2\pi}}=\frac{\tau²}{2\pi}.$$

For the unnormalized grid kernel, a single oriented boundary contributes $D_2$ at $(i,i)$ and $g_l(x_l\cdot x_i)D_1$ at $(i,l)$ and $(l,i)$, times this prefactor. For the population row, the changing input gate is multiplied by the scalar product of $x_i$ with the tangential unit orientation divided by $\pi$, which vanishes on this boundary. Smooth bulk first variations are opposite in a mirrored pair. These statements describe the first-order boundary model. For the mirrored cosine-plus-constant target, the fixed-grid reduction gives an asymptotic remainder. Quantitative control of that remainder at a specified finite width is a separate requirement. [Finite-network limit](boundary-limit.md)

Write $b=(2+\tau)/(\pi²\lambda_0)$ where $\lambda_0$ is the eigenvalue of $K_\tau/N$ on constants. Applying the row projection $p=b\mathbf{1}^T/N$ to the boundary Gram drift and subtracting it from the population row leaves a scalar integral. In particular $N^{-1}\sum_{l\ne i}g_l(x_l\cdot x_i)=-1/(2N)$ on each oriented odd-grid face. For the sign convention $R=y-f$, the resulting model for $\sqrt m N²(EY_\tau-Z_\tau)$ is

$$C_\tau(N)=\frac{\tau² b N}{2\pi}\sum_{i,\phi}\int_0^\infty \big[(s/2-u)D_1-sD_2\big]\,dt,\qquad \kappa=C_2-C_{1/2}.$$

For $y=1$ the residual stays constant across grid nodes, $s=e^{-\lambda_0 t}/N$ and $u=-s/2$. The paired $D_1$ vanishes identically. The single attracting branch collects mass $\int_0^t s(v)dv$ with $g_*=1/2$, hence $D_2=-\tfrac14\int_0^t s(v)dv$. Performing the time integral yields $C_\tau=\tau² b/(8\pi\lambda_0²)$. The constant target retains the half-power law in this model through the diagonal Gram contribution.

At fixed odd $N$, the constant-target paired coefficient is strictly positive and stays bounded away from zero in an open neighborhood in grid-target space. The finite-network statement is a lower limit for every measurable selection; almost every target in that neighborhood has a unique positive limit. [Target-generality proof](target-generality.md)

## Repelling continuation

At $N=3$ and $y=1+\cos u$, two orientations have the exact identity $u=-s/2$, because their only active neighbor has the same target harmonic. For $\tau=1/4$ and $1/2$, $s$ changes sign. An attracting face with positive accumulated mass becomes repelling. At the scalar inclusion level, immediate departure and indefinite pinning with $g=1/2$ are both admissible after that instant. On this face the projected integrand is $s(D_1-D_2)$ and depends on the retained mass.

Let $A$ be the absolute integral of $s$ before the reversal and $J$ its signed integral afterward. Permanent pinning adds $AJ/4$ to the face integral relative to immediate release. The implementation uses this analytic expression to handle the simultaneous zeros. Permanent pinning lowers the single-copy coefficient by $1.88775\times10^{-5}$ at $\tau=1/4$ and approximately $2.07\times10^{-9}$ at $\tau=1/2$. The finite random network breaks the reflection symmetry through its empirical residual difference. The fixed-grid proof uses this fluctuation to force departure and shows that either outgoing side has the same limiting absolute displacement. Numerical time stepping introduces a further approximation. [Finite-network release argument](boundary-limit.md) · [Coefficients for both scalar continuations](../results/boundary_transport.csv)

## Numerical evaluation and other targets

For a constant plus an arbitrary first harmonic, $s$ and $u$ are linear combinations of two decaying exponentials. The change of variable $z=e^{-\min(\lambda_0,\lambda_1)t}$ gives velocities with an elementary primitive on $[0,1]$. A final substitution $z=v^4$ resolves late sign changes near zero. Adaptive quadrature split at the sign switches was repeated with tolerances $10^{-6}$ and $10^{-9}$. The largest change across 90 coefficients for three targets is $3.27\times10^{-8}$. The independent endpoint calculation agrees within $5.69\times10^{-11}$ on the 60 shared scalar coefficients. These checks establish numerical agreement inside the model. The network sampling uncertainty in the first table is larger. [Time integral](../boundary_transport.py) · [Independent endpoint coefficients](../results/kink_projection.csv)

The shifted-phase target $1+0.3\cos u-0.7\sin u$ gives paired coefficients 1.0327, 1.9138, 2.7642, 3.6078, 4.4383 and 6.1101 over the six tested grids. A second implementation takes a grid target, diagonalizes the circulant residual flow, and represents the velocities by finite sums of real powers of $z$. Factoring out the smallest exponent and recursively isolating derivative zeros partitions the interval into monotone pieces for root finding. It rejects coincident switches that need an explicit selection. The target $1+\cos u+0.25\cos 2u-0.15\sin 2u$ gives paired coefficients 3.1155, 4.8885, 6.2734, 7.6638 and 10.5607 on grids 5 through 15. These examples extend the numerical check to both phases and higher frequencies. [Multimode calculation](../boundary_transport_multimode.py) · [Multimode coefficients](../results/boundary_transport_multimode.csv)

Run the commands from the `experiments/` directory.

```sh
export OPENBLAS_NUM_THREADS=1
python boundary_transport.py --output results/boundary_transport.csv
python boundary_transport_multimode.py --output results/boundary_transport_multimode.csv
python boundary_transport_compare.py
python boundary_transport_check.py
python boundary_transport_targets.py --library /tmp/circle_relu_flow.so --output results/boundary_transport_targets.csv --summary results/boundary_transport_target_comparison.csv
```

A separate mirrored full-network run used 24 shared seeds at widths 32,768, 131,072 and 524,288 on grids 5, 7 and 11. At the three widths, all 18 single-copy and nine paired predictions for the shifted-phase target fell in the pointwise 95% intervals. For the second-harmonic target at the largest width, the paired model overpredicted the observed contrast on grids 5 and 7. A replication at $h=1/16$ with 96 seed families gave 2.983 [2.921, 3.045] against 3.116 for grid 5 and 4.688 [4.560, 4.817] against 4.888 for grid 7. These discrepancies limit finite-width calibration for that target. Increasing the width, controlling the time discretization and analyzing the next term would be necessary to determine their asymptotic behavior. [Target comparison](../results/boundary_transport_target_comparison.csv) · [Refined replication](../results/boundary_transport_target_refinement_summary.csv)

```sh
python boundary_transport_targets.py --library /tmp/circle_relu_flow.so --workers 8 --widths 524288 --grids 5 7 --targets second_harmonic --seeds 96 --step .0625 --output results/boundary_transport_target_refinement.csv --summary results/boundary_transport_target_refinement_summary.csv
```
