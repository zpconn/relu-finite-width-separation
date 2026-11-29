# What happens when width is proportional to the squared grid size?

The fixed-grid coefficient predicts $S_m(N)\approx\kappa(N)/\sqrt m$ at sufficiently large width for each grid. Along $m/N^2\to c\in(0,\infty)$, a typical neuron's angular displacement and the angular spacing of the grid hyperplanes are comparable. We can prove that a **positive fraction of the trained neurons change gates at multiple distinct nodes over any fixed training interval**. For the paired interpolation shortfall itself, the evidence at these ratios is numerical.

## A critical-scale gate theorem

Use mirrored Gaussian initialization, both layers trained, $y=1+\cos u$, and a fixed $\tau>0$. Fix $T>0$, take odd $N\to\infty$ and even $m$ with $m/N^2\to c>0$. Let $P_j(T)$ be the fraction of neurons whose binary masks at times zero and $T$ differ at $j$ or more grid nodes. For each fixed integer $j\ge1$ and every measurable compatible Clarke selection,
$$P_j(T)\ \longrightarrow\ \mathbb E_\phi\left[1+\sqrt{(j-1)^2+d_\phi^2}-\sqrt{j^2+d_\phi^2}\right],\qquad
d_\phi=\frac{\tau(1-e^{-\lambda_1T})|\sin\phi|}{4\pi\lambda_1\sqrt c},\quad
\lambda_1=(1+\tau)/8,$$
in probability and in mean, with $\phi$ uniform on the circle. For $j=2$ the limit is strictly positive at every finite $c$. It decays as $\tau^2(1-e^{-\lambda_1T})^2/(128\pi^2\lambda_1^2c)$ when $c$ increases. This statistic counts different final signs. It gives a lower bound on the fraction visiting at least that many different faces.

**Residual on a fixed interval.** Write $\epsilon=1/\sqrt m$, $D=y-f$ and $R_0=|a(0)|+\|w(0)\|$ for a neuron. Loss dissipation and the mirrored initialization bound the RMS norm of $D$ on $[0,T]$ by the RMS norm of $y$. Integrating the neuron equations bounds the displacement of each parameter triple by $C_T\epsilon R_0$. A changed gate at $i$ therefore requires $|w(0)\cdot x_i|\le C_T\epsilon R_0$. Uniformly over $N$ nodes, the empirical averages of $R_0^2$ on those tubes are $O_p(\epsilon)$: the mean and variance of the weighted indicator are $O(\epsilon)$, truncation of $R_0$ at a sufficiently large multiple of $\sqrt{\log m}$ has negligible probability, and Bernstein's inequality applies before union over the nodes. At initialization the maximum entry error of the unnormalized Gram is $O_p(\epsilon\sqrt{\log m})$ by the same concentration for Gaussian quadratic envelopes. Changes to any one kernel entry involve at most its two gate tubes and the continuous parameter motion. Dividing the Gram by $N$, the RMS operator error from the population kernel is consequently $o_p(1)$ throughout $[0,T]$. Duhamel's formula on this bounded interval gives $\sup_{t\le T}\|D(t)-D^*(t)\|_{\rm RMS}=o_p(1)$, where
$$D_l^*(t)=e^{-\lambda_{0,N}t}+e^{-\lambda_{1,N}t}\cos\theta_l.$$
No inverse of the high-frequency spectral gap enters a bounded-time estimate. The concentration event and these bounds apply simultaneously to all selected trajectories. [Tube concentration and kernel normalization](uniform-width.md)

**Angular displacement.** Restrict first to a compact set of Gaussian marks with initial radial norm $R=\|w(0)\|$ bounded away from zero. Let $\phi$ be the initial direction of $w$, and unwrap its direction $\phi(t)$ continuously. The angular equation is
$$\dot\phi(t)=\epsilon\tau\frac{a(t)}{\|w(t)\|}Q_N\{D_l(t)g_l(t)\sin(\theta_l-\phi(t))\}.$$
The RMS residual error contributes $o_p(1)$ inside this grid mean. The half-circle indicator times the smooth population residual and sine has bounded angular variation uniformly in $t\le T$ and in the orientation. Thus its grid mean differs from its circular integral by $O(1/N)$, including any gate value at an exact grid-face contact. The integral against the constant mode is zero. For the cosine mode, putting $v=\theta-\phi(t)$ and integrating over $[-\pi/2,\pi/2]$ gives $-\sin(\phi(t))/4$. On the compact set the parameters stay $O_T(\epsilon)$ from initialization; $\lambda_{1,N}\to\lambda_1$. Uniformly over the retained particles,
$$\frac{\phi(T)-\phi}{\epsilon}=-\frac{\tau a(0)}{4R}\sin\phi\ \frac{1-e^{-\lambda_1T}}{\lambda_1}+o_p(1).$$
The initial signs of mirrored readouts reverse this motion and preserve its absolute size.

**Counting different masks.** For odd $N$ the gate rays form a lattice with spacing $\pi/N$ on the circle. On compact marks the displacement is smaller than $\pi$ for large $N$, so each ray between the two endpoint angles corresponds to a different training node. Its count depends on the initial phase modulo $\pi/N$ and the displacement in units of this spacing. For uniform $\phi$, the fractional part of $N(\phi-\pi/2)/\pi$ converges jointly with $\phi$ to an independent uniform phase. This follows by partitioning the circle into equal lattice cells and taking Riemann sums against continuous tests. It also holds jointly with the independent marks $a,R$. Bounded tests of these initial variables have empirical mean variance $O(1/m)$ across independent mirrored pairs. Conditional on the macro marks, the limiting displacement in lattice units has absolute size $d_\phi |a|/R$. The endpoints lie on a lattice boundary with limiting probability zero because the initial microscopic phase has a density independent of the macro marks. Thus the $o_p(1)$ error in lattice units leaves the limiting mask-count fraction unchanged. Compact truncations may now be removed since their excluded fraction converges to the corresponding Gaussian tail mass.

For a uniform starting phase and displacement of length $v$ in lattice units, the probability of passing at least $j$ boundaries is $\min(1,\max(0,v-j+1))$. Isotropy of the standard normal triple gives $\mathbb P(|a|/R>t)=1-t/\sqrt{1+t^2}$: the absolute direction cosine $|a|/\sqrt{R^2+a^2}$ is uniform on $[0,1]$. Averaging over this ratio integrates its tail between $j-1$ and $j$, giving the stated expression. Each fraction is bounded by one, so convergence to a constant in probability implies convergence in mean.

**Fixed-time numerical check.** We recorded 1,152 snapshots at $T=4,16$, on grids 5, 11 and 21, across all three width ratios, both rates and 32 matched mirrored seeds using Heun steps of $1/16$. At $N=21,T=16,\tau=2$, the observed fractions with two or more changed nodes were 1.144% [0.955%, 1.334%], 0.290% [0.240%, 0.339%], and 0.0709% [0.0597%, 0.0820%] at ratios 2, 8 and 32. The critical-limit formula gives 1.089%, 0.278% and 0.0699%. Across both horizons, rates and the three ratios, eleven of twelve pointwise 95% intervals at each grid include the asymptotic value. [Snapshot archive](../results/threshold-critical-gates.csv) · [Fractions and predictions](../results/threshold-critical-gates-summary.csv)

## Geometry already visible at initialization

For a unit normal-travel budget, call $i$ a candidate if $|w\cdot x_i|<|a|/\sqrt m$. Conditional on $a,R$ the mean number of candidates is $2N\arcsin(\min(1,|a|/(R\sqrt m)))/\pi$. The random angular offset rounds this value to either adjacent integer. Consequently the probability of at least two candidates is exactly
$$\int_1^2\left[1-\frac{\sqrt m\sin(\pi t/(2N))}{\sqrt{1+m\sin^2(\pi t/(2N))}}\right]dt.$$
At fixed ratio this converges to $1+\sqrt{1+k^2}-\sqrt{4+k^2}$ with $k=2/(\pi\sqrt c)$. The limits at ratios 2, 8 and 32 are 4.66%, 1.24% and 0.315%. This two-sided potential-tube calculation is distinct from the actual one-direction angular displacement in the gate theorem.

## Paired endpoint experiment

The trained-network scan uses $m=cN^2$ exactly, $c=2,8,32$, $N=5,7,9,11,15,19,21$ and 32 independent mirrored seed families shared across grid, ratio and rate. The grouped solver runs $\tau=1/2,2$ at $h=1/4$ until block-end training RMS falls below $10^{-9}$ or the predecessor horizon is reached. All 1,344 copies reached the RMS threshold and every initial training Gram had full rank. For each draw the raw shortfall is $c_N-N^2(Y_{1/2}-Y_2)$. The exact frozen empirical NTK endpoint and its linear zero-mean static control are calculated on the same initial parameters. We also subtract the centered per-draw microscopic flux control with its exact finite-width Gaussian expectation. Its expectation is zero even at critical widths, so it can be used without assuming that the isolated-face prediction is accurate there. [Raw trajectories](../results/threshold-critical.csv) · [Matched face controls](../results/threshold-critical-layer.csv) · [Control centering](boundary_control_check.md)

At $N=21$, the infinite-width contrast coefficient is 0.24660. The table gives pointwise Student 95% intervals across seed families. The dynamic column is the mean shortfall in excess of the matched static shortfall.

| $m/N^2$ | $m$ | Observed shortfall with both controls | Matched static shortfall with linear control | Dynamic contribution | Fixed-grid extrapolation $\kappa(21)/\sqrt m$ |
|---:|---:|---:|---:|---:|---:|
|2|882|0.1656 [0.0656, 0.2656]|−0.0191 [−0.0489, 0.0107]|0.1470|0.3790|
|8|3,528|0.1235 [0.0982, 0.1489]|−0.0065 [−0.0149, 0.0019]|0.1067|0.1895|
|32|14,112|0.0761 [0.0682, 0.0840]|0.0019 [−0.0003, 0.0041]|0.0740|0.0947|

Both-control intervals exclude zero on all seven tested grids at ratios 8 and 32, and on four of seven grids at ratio 2. At each of the 21 cells the fixed-grid extrapolation lies above the pointwise interval. These comparisons share seeds, and the intervals are marginal. In 24 paired step refinements at $N=5,15,21$, ratios 2 and 32, the largest change in the paired shortfall from $h=1/4$ to $1/16$ was 0.00692. The largest at $N=21$ was 0.00110. At $N=21$ the fast-copy fractions with two or more different endpoint gates were 1.24%, 0.288% and 0.0733%, respectively. [All 21 cells](../results/threshold-critical-summary.csv) · [Refinements](../results/threshold-critical-refined.csv)

Positive measured shortfalls over these grids and the multiple-gate theorem give distinct evidence. The theorem determines the bounded-time gate statistic at every finite width ratio. Establishing a necessary $m\gg N^2$ condition for the **expected interpolation contrast** still requires the signed contributions of multiple faces, control of the slow residual modes, and passage to the final training time in this regime. Numerical endpoint comparisons over finitely many grids cannot supply that lower bound.

## Reproduction

Run from the `experiments/` directory with NumPy and SciPy. The runners create new output files.

```sh
g++ -std=c++17 -O3 -shared -fPIC relu_flow.cpp -o /tmp/circle_relu_flow.so
export OPENBLAS_NUM_THREADS=1
python3 threshold-critical.py --library /tmp/circle_relu_flow.so
python3 threshold-critical.py --library /tmp/circle_relu_flow.so --grids 5 15 21 --ratios 2 32 --seeds 4 --step .0625 --output results/threshold-critical-refined.csv
python3 threshold-critical-control.py
python3 threshold-critical-summary.py
python3 threshold-critical-gates.py --library /tmp/circle_relu_flow.so
```
