# What changes when a gate moves?

At three equally spaced points on a circle, the functions $1$ and $1+\sin^2(3u)$ agree. Yet the first averages to one around the circle and the second to $3/2$. Fitting the same labels leaves room for different predictions between the points. This paper asks which average training actually produces, and how that answer changes when the hidden weights learn faster. [Paper](../paper/manuscript.md)

## The paired experiment

Place $N$ training inputs at angles $u_i=2\pi i/N$ and write $x(u)=(\cos u,\sin u)$. The grid mean $Q_N f$ averages the $N$ values $f(x(u_i))$. The circle mean $Qf$ averages over every angle. Both targets in the moving-gate experiment, $y=1$ and $y=1+\cos u$, have grid mean one.

A width-$m$ ReLU network predicts
$$
 f(x)=m^{-1/2}\sum_{j=1}^m a_j\max(w_j^\top x,0).
$$
The hidden vector $w_j$ determines which half-circle turns unit $j$ on. Its readout $a_j$ sets the sign and magnitude of that unit's contribution. Draw $m/2$ independent standard Gaussian triples $(a_j,w_j)$ and add a second unit $(-a_j,w_j)$ for each. The resulting network has $f_0(x)=0$ for every $x$. This **mirrored initialization** preserves random orientations and gradient directions even though it cancels the initial prediction.

Train two copies from those exact parameters. Both use the loss $(2N)^{-1}\sum_i(f(x_i)-y_i)^2$, updated continuously by full-batch gradient flow. For the readouts the learning rate is one. For the hidden vectors it is $\tau=1/2$ in the slow copy and $\tau=2$ in the fast copy. Record $D=N^2(Qf_{1/2}-Qf_2)$, taking both circle means at the same observation time. Averaging $D$ over initial draws gives the finite-width response $s_m$. For ReLU, one unit contributes $a_j\|w_j\|/(\pi\sqrt m)$ to the angular mean. [Model and observable](../paper/manuscript.md) · [Exact angular mean](../formal/StrataEndpointAudit.lean#L25)

## A reference prediction and its signed error

The tangent kernel measures how a gradient step driven by errors at the training points changes predictions elsewhere. The infinite-width reference replaces the initial kernel by its Gaussian population mean and evolves the resulting linear prediction rule. On this symmetric grid, its circle prediction for a mean-one target at interpolation is a scalar $b_{\tau,N}$. The two-rate reference is $c_N=N^2(b_{1/2,N}-b_{2,N})$. At a finite observation time use the reference trained for that time. The signed shortfall is $S_m=c_N-s_m$. Positive $S_m$ means the slow-minus-fast contrast falls below its reference. The sign belongs to the average. A single draw can lie on either side. [Population predictor](../formal/SmoothPopulationSlope.lean#L208)

If the activation is smooth, changing a parameter a little changes its derivative a little. For a mirror pair the two initial kernel contributions agree, but their first changes under the common training residual cancel. A related cancellation occurs if we freeze each ReLU unit's initial active half-circle at *every* training and observation point and continue to train both layers. The initial kernel still fluctuates across draws. Its linear fluctuation has mean zero. Together these facts give a signed bias bounded by $C/m$ under the hypotheses and on the time window in Theorem 1. The infinite-time smooth result conditions on a common high-probability event. For globally frozen ReLU the endpoint result holds under the whole Gaussian law. [Proof of the inverse-width bound](../paper/smooth-proof.md)

## Where a square root enters

A live ReLU gate changes as $w_j$ rotates. For a unit that starts close to perpendicular to a training point, a small rotation can make the derivative of its feature jump. On the scale of this motion, a strip of initial normal projections of width proportional to $1/\sqrt m$ contains order $\sqrt m$ neurons on average. Each carries weight of order $1/m$ in the empirical training kernel. This count explains the possible size $1/\sqrt m$. Determining the sign requires integrating crossings and periods spent on the boundary along the trained path.

At a boundary, gradients from the two sides can point toward it. A trajectory can then remain on that boundary for an interval, a behavior called sliding. A number $g$ between zero and one describes the gate's contribution to the allowed velocity there. Inside a strictly positive or strictly negative half-space, $g$ is one or zero and $g^2=g$. Sliding can give $g^2<g$. The constant target isolates this effect. In the scalar limit the integrated change of the first gate moment cancels, while the squared-gate contribution survives. For the mixed target the first cosine mode also drives motion. Theorem 2 proves a strictly positive shortfall coefficient for both targets and every measurable choice of allowed full-network trajectories. [Moving-gate proof](../paper/relu-proof.md) · [Sliding statement](../formal/HeadlineReLU.lean#L165)

The two grid limits use different normalizations. First fix an odd $N\ge3$ and send the even width $m$ to infinity. The limit of $\sqrt m\,S_m$ defines the coefficient $\kappa(N)$. Then let $N$ grow through odd values. For $1+\cos u$, $\kappa(N)/N$ approaches a value between 0.53930430860 and 0.53930430862. For $y=1$, $\kappa(N)$ itself approaches $21\pi^3/800$, about 0.813915. The targets share an infinite-width reference at every grid size and differ in how their leading finite-width corrections scale with the grid. [Coefficient laws](../paper/statement-audit.md)

At $N=3$ the mixed-target face integral evaluates numerically to 1.304715. The step-corrected direct estimate at width $2^{31}$ is 1.304161. Combining that width with two smaller widths according to the registered extrapolation gives 1.304832, with a sampling interval of [1.304439, 1.305226]. The theorem identifies the limiting face integral. The interval quantifies sampling variability of a particular estimator. [Calibration study](../paper/empirical-study.md) · [Numerical uncertainty](../paper/numerical-appendix.md) · [How to inspect the proof](proof-guide.md)
