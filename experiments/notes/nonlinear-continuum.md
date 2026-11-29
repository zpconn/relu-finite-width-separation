# Nonlinear continuum check of the mirrored ReLU coefficient

For a constant target, deterministic integration of the nonlinear Gaussian population reproduces the five predicted paired coefficients to within 7 parts per million. On the three-point grid with target $1+\cos u$, an event-resolved nonlinear calculation gives the paired coefficient to three significant figures under independent mesh, time-step and width-parameter refinements. The comparison uses finite kicks and the actual training residual. The face coefficient enters only after the calculations, in the table join. [Paired outputs and references](../results/nonlinear-continuum-summary.csv)

## Which expectation is integrated

Write $Q_N$ for the mean over the grid, $P$ for the circle mean, $\epsilon=m^{-1/2}$, and $[z]_+=\max(0,z)$. A unit-mass continuum of neurons starts from the joint Gaussian law of $(a,w_x,w_y)$, with positive and negative copies of the readout paired at the same hidden coordinates. It evolves by

$$
f(x)=\epsilon^{-1}\int a[w\cdot x]_+\,d\mu,\qquad
\dot a=\epsilon Q_N[(y-f)[w\cdot x]_+],\qquad
\dot w=\epsilon\tau a Q_N[(y-f)g(x)x].
$$

All entries of $f$ on the training grid determine the velocities of every neuron. The initial output vanishes. Let $Y=Pf(\infty)$, and let $Z=q_0^\top G_0^{-1}y$ denote the initial tangent interpolant using the same quadrature masses in both its population row and training Gram matrix. The reported observable for each copy is $N^2(Y-Z)/\epsilon$. The paired observable is the fast copy $(\tau=2)$ minus the slow copy $(\tau=1/2)$. Both drivers cancel any small terminal grid residual with the initial readout projection. The raw files give the output, static baseline and training residual separately. Static initialization bias from sampling finitely many pairs belongs to the original random ensemble.

The Gaussian radial integral is exact here. Multiplying a neuron's initial $(a,w)$ by a positive scalar multiplies its complete trajectory by that scalar at a fixed common residual drive. Its output contribution scales quadratically. The joint Gaussian radius is independent of its direction and has mean square three. The remaining variables are $a_0=\cos\theta,\ |w_0|=\sin\theta$, with weight $\sin\theta\,d\theta$ on $[0,\pi/2]$, uniform hidden azimuth, and equal readout signs. Parameters, reflected differences and integration sums use extended precision on x86-64. The circle mean of one neuron is $a|w|/\pi$.

## Constant target

Rotational symmetry makes the grid output scalar throughout training. Use the integrated residual $U=\int_0^t(1-f)\,ds$ as the independent variable. In each sector the vector $V=Q_N(gx)$ lies along its bisector and has length $v=[2N\sin(\pi/(2N))]^{-1}$. If $p,q$ are the initial coordinates of $w$ along and perpendicular to $V$, then $q$ stays fixed, and $(p,\sqrt\tau a)$ undergoes a hyperbolic rotation through $\epsilon\sqrt\tau v U$. The first zero of a training projection locates gate capture. The exact tangential flow then uses the projection of $V$ onto the face. The implementation continues tangentially on that face, and holds a particle stationary if it reaches the hidden origin, both admissible Clarke selections under this scalar drive. The diagnostic measures actual capture and absorption masses. Their largest values in the finest panel are below $4.9\times10^{-7}$ and $2.2\times10^{-13}$, respectively. [Exact characteristic solver](../nonlinear_constant.py)

A scalar root solve sets the evolved output to one. At each candidate clock, bisection of the exact first-contact condition splits each polar slice before angular quadrature. This resolves the narrow bands without sampling their starting coordinates from the limiting transport law. There is no temporal step in this solution. The independent coupled solver, which advances the full grid residual without using rotational symmetry, gives $0.146138,0.838106$ for the two copies at $N=3,\epsilon=10^{-5}$ on a coarse spatial mesh. [Coupled control](../results/nonlinear-coupled-constant.csv)

| Grid | Slow | Fast | Paired | Predicted paired |
|---:|---:|---:|---:|---:|
| 3 | 0.14577431 | 0.83894266 | 0.69316835 | 0.69317268 |
| 5 | 0.15187083 | 0.92145850 | 0.76958767 | 0.76959260 |
| 7 | 0.15344341 | 0.94462919 | 0.79118578 | 0.79119089 |
| 9 | 0.15407675 | 0.95421304 | 0.80013629 | 0.80014147 |
| 11 | 0.15439426 | 0.95907472 | 0.80468046 | 0.80468567 |

The table uses $\epsilon=6.25\times10^{-7}$ and order 48 Gaussian quadrature. At fixed kick, raising the order from 24 to 48 changes a paired value by at most $5.8\times10^{-7}$. At order 48, shrinking the preceding kick by four changes it by at most $1.55\times10^{-5}$. The finest errors in the individual copies reach 6.1 parts per million. All table entries come directly from finite-kick endpoints without extrapolation. [Coarse finite kicks](../results/nonlinear-constant.csv) · [Independent kick and order refinements](../results/nonlinear-constant-fine.csv)

## Three-node cosine calculation

For unequal labels the residual direction changes in time. The driver advances a finite weighted quadrature of the coupled nonlinear population. At the start of each time step it recomputes $r=y-f$, and uses $N^{-1}\int_0^h e^{-(G_0/N)s}r\,ds$ as that step's integrated residual. Each particle then follows the resulting constant-force characteristic exactly, splitting at training-face crossings and readout reversals. This first-order time discretization is exact for the linearized grid drive. Comparison at half the time step measures the effect of using it on the nonlinear system. On attracting faces the solver enforces zero normal speed. On a repelling face it chooses immediate release into the active side when that one-sided force points outward. The solver reports a competing-face or origin event as an integration failure. The archived coupled calculations finished without these failures. [Coupled driver](../nonlinear_particles.py) · [Event solver](../nonlinear_particles.cpp) · [Independent DOP853 and semigroup checks](../nonlinear_particles_check.py)

The spatial mesh resolves both sides of every training face with five near-face panels on each side, and a separate Gaussian rule in the sector interior. Near-face angular widths scale with $\epsilon(|a_0|/|w_0|+\epsilon)$. The coupled rule conditions on $\theta\ge\arctan(c\epsilon)$ and normalizes the retained weights in both $Y$ and $Z$. The excluded probability is $1-\cos(\arctan(c\epsilon))$. The numerical cutoff test below measures its effect separately from time and quadrature orders. The full-sphere constant solver includes those directions. For small-kick readouts the difference of two hidden radii is evaluated through their factored squared difference before division by $\epsilon$.

| N=3 cosine calculation | Kick | Slow | Fast | Paired |
|---|---:|---:|---:|---:|
| Spatial baseline, orders 8/24/8 | 2.5e−6 | 0.413240 | 1.717829 | 1.304589 |
| Twice the temporal resolution | 2.5e−6 | 0.413241 | 1.717790 | 1.304549 |
| Half the polar cutoff | 2.5e−6 | 0.413247 | 1.717857 | 1.304609 |
| Smaller kick, same spatial baseline | 6.25e−7 | 0.413259 | 1.717932 | 1.304673 |
| Spatial orders 12/48/10 | 2.5e−6 | 0.413184 | 1.718024 | 1.304840 |
| Combined fine rule, orders 12/64/10 | 2.5e−6 | 0.413178 | 1.717796 | 1.304618 |
| Combined fine rule, smaller kick | 6.25e−7 | 0.413192 | 1.717882 | **1.304690** |
| Microscopic reference | Limit | 0.413202 | 1.717917 | **1.304715** |

The spatial baseline uses $h=0.125+0.015t$ and cutoff $c=10$. The combined fine rule uses half that time step, $c=6$, and 234,000 weighted pairs. At the smallest kick the final training RMS is below $8\times10^{-11}$ for both copies. The finest paired discrepancy is $-0.0000250$, or $-19$ parts per million. The displayed refinement range spans $0.000291$ in the paired observable. This gives a numerical sensitivity estimate. Discretization error has no rigorous enclosure at these settings. The initial coarse band order six produced the smaller estimate 1.30068 at the same baseline kick, showing why angular refinement matters. [All N=3 comparisons](../results/nonlinear-continuum-summary.csv)

At $N=3,\tau=1/2$ the two equal-label nodes give an exact reflection symmetry. One attracting face becomes repelling when its residuals change sign together in the symmetric limit. Holding mass at this face indefinitely would change the slow coefficient from 0.413201682394 to 0.413201680326. The immediate-release rule in the coupled integration approximates an admissible continuation. The continuum mesh lacks the random antisymmetric perturbation of finite Gaussian pairs that chooses the departure side almost surely in the network. Both sides give the same leading absolute displacement at this resonance. The numerical precision here cannot distinguish a $2.1\times10^{-9}$ continuation effect. [Resonance calculation](boundary_transport.md) · [Finite-network unfolding](boundary-limit.md)

## Larger cosine grids and statistical scope

| Grid | Coarse coupled | Refined coupled | Predicted paired | Refined relative discrepancy |
|---:|---:|---:|---:|---:|
| 5 | 2.40535 | 2.41324 | 2.41451 | −0.053% |
| 7 | 3.60926 | 3.60475 | 3.60649 | −0.048% |
| 9 | 4.69423 | 4.68724 | 4.69110 | −0.082% |
| 11 | 5.83398 | 5.81731 | 5.81887 | −0.027% |

These two rules establish computational feasibility. The larger-grid experiment simultaneously changes the kick, angular rule, cutoff and time resolution. It provides no independent three-digit convergence test at those grids. [Coarse grid study](../results/nonlinear-cos-grid-pilot.csv) · [Refined grid study](../results/nonlinear-cos-grid-refined.csv)

This continuum calculation first integrates a common nonlinear residual over deterministic Gaussian mass at fixed $\epsilon$ and then reduces $\epsilon$. In the original finite-network experiment, the $m/2$ independently sampled *pairs* generate a random Gram, a random residual and random gate histories. Integrating the initial direction of one representative neuron cannot average that product measure at fixed width. In particular, the independent 33,554,432-neuron cosine cohort and its two-width extrapolation missed the three-significant-digit target. The continuum agreement supports the nonlinear transport calculation while the finite-network precision condition for Lean remains unmet. [Independent 32M holdout](boundary_transport_precision.md)

## Reproduction

The exact constant calculation needs Python with NumPy and SciPy. The coupled solver also needs a C++17 compiler. The following commands reproduce the finest rows and join the archived cohorts. The full thirteen-cohort commands appear in the repository reproduction guide. [Complete commands](../REPRODUCE.md)

Run the commands from the `experiments/` directory.

```sh
export OPENBLAS_NUM_THREADS=1
python nonlinear_constant.py --epsilon 1e-5 2.5e-6 6.25e-7 --orders 24 48 --output results/nonlinear-constant-fine.csv
g++ -O3 -std=c++17 -fPIC -shared nonlinear_particles.cpp -o /tmp/circle-particles.so
python nonlinear_particles_check.py --library /tmp/circle-particles.so
python nonlinear_particles.py --library /tmp/circle-particles.so --target cos --epsilon 2.5e-6 6.25e-7 --theta 12 --band 64 --bulk 10 --cutoff 6 --step .0625 --growth .0075 --output results/nonlinear-cos-fine.csv
python nonlinear_continuum_summary.py
```
