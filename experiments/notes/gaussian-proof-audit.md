# Independent checks of the Gaussian transfer and the smooth endpoint obstruction

## Fixed-grid Gaussian ReLU coefficient

I checked the reduction with $r=f-y$, $Q=\mathbf 1^T/N$, and
$F_m=f_0|_{\rm grid}$. For each copy the static predictor uses the same
initial parameters as the nonlinear trajectory. In the population limit,
$Z_{\tau}=Q_{\rm circ}f_0+b_{\tau,N}Q(y-F_m)$, so
$N^2(Z_{1/2}-Z_2)=c_N X_m$, where $X_m=1-QF_m$. Consequently the
shortfall coefficient for a trained shift of sign $Y_\tau-Z_\tau$ is
$\mathbb E[X(C_{2,N}(F)-C_{1/2,N}(F))]/d$ with scalar
$d=1+QCQ^T$. The two copies can use the same random $F$. Linearity of
expectation, including the common factor $X$, suffices. The coefficient
$C$ here includes the $N^2$ output scaling.

**Conditioning and the tube.** For compactly supported test marks at a
fixed face, the expectation of the $1/(m\epsilon)$-normalized signed
tube measure tends to normal density at zero times Lebesgue measure
in the signed normal coordinate and the Gaussian mark law. Its variance
is $O((m\epsilon)^{-1})$. Thus for fixed $N$ the finite list of face
measures converges jointly in probability to deterministic measures.
This gives joint convergence with $F_m\Rightarrow F$ even though $F_m$
uses every neuron in those measures. A CLT for $F_m$ by itself would
not justify replacing the actual conditional tube law. The compact
cutoffs on residual size and absolute marks can be increased after
establishing this local statement. For the smooth within-sector terms
the common realized residual multiplies an initial empirical tensor
centered by readout parity. On each compact set the tensor converges in
probability to zero before multiplying by that bounded common residual.
Neither step assumes posterior independence of readout signs.

**The state-selection issue.** Fix $t,z_0\ne0$ and all residual coordinates
orthogonal to the nodal sine vector. Varying its coefficient adds a
strictly signed multiple of $e^{-\lambda_1 t}$ to both scalar velocities.
For $M=(N-1)/2$ the elementary identity
$\sum_{j=1}^M\sin(4\pi j/N)=-\tfrac12\tan(\pi/N)$ gives the nonzero
factor $\mp\tan(\pi/N)/(4N)$. The factor stays nonzero on both orientations
and after changing the readout sign. It leaves the self-kick unchanged.
For ordered parameters, the derivative of their state separation is
strictly positive on negative separation when the self-kick is
nonpositive, and on positive separation when it is positive. At a
switch into the positive-self-kick interval, the strictly positive
parameter gap uniformly exceeds the gate ambiguity for a short time.
This justifies the comparison across an interval spent at the wall.
The reachable endpoint ranges therefore have disjoint interiors. A
countable set of parameters contains every range of positive length.
The compact-graph argument gives Borel endpoint extrema, so conditioning
on the independent Gaussian sine coordinate and applying Fubini over
$z_0$ is valid. The restriction $z_0\ne0$ discards a null set of the
continuous *initial* normal measure. It does not discard mass captured
later. This proves the stated almost-everywhere uniqueness for the
Gaussian limiting residual. It selects no special continuation on the
deterministic resonant residual.

**Continuity of the integrated observable.** Let $e\in\{-1,1\}$ be the
branch sign, $I=1_{z_0>0}$ and $\dot z=e(u+sg)$. The single-branch identity
is
$$
(s/2-u)(g-I)-s(g^2-I)
=-\tfrac e2\frac{d}{dt}|z|+(I-\tfrac12)(u+sI).
$$
It follows by applying the absolutely continuous chain rule to $[z]_+$;
on a sticking set $\dot z=0$ almost everywhere. It determines the
projected integral from the endpoint, also for weak-star limits of gate
choices. Summing over signs cancels the initial absolute-value term.
The normal change of variable contributes $\tau|a|$. Multiplying by
the hidden weight and averaging readout signs gives
$\varphi(0)\mathbb E|a|^3/2=1/\pi$. These checks reproduce the fast-minus-slow
sign and the branch normalization in the proposed Gaussian coefficient.

One way to make the joint subsequence argument explicit is to decorate
each empirical mark in a compact cutoff with its *actual* selected
finite-network scalar path on $[0,T]$. Equi-Lipschitz bounds give tightness
of these finite measures on mark times path space. In a convergent
subsequence their first marginals are the deterministic limiting tube
law, jointly with the random limiting $F$. The vanishing uniform
velocity error and the closed-graph proof imply that every limiting
measure is carried by paths solving the limiting inclusion with its
marks and that same $F$. For example, an excluded open neighborhood
with compact closure disjoint from the graph cannot contain a sequence
of approximate paths of vanishing error. Almost every limiting mark
admits exactly one path for almost every $F$, so disintegration over
marks identifies the path measure and its integrated branch flux.
This argument permits selection to depend on the full finite sample.
The displayed $L^{1+\eta}$ radial majorant is integrable for $\eta<1$
by the two-dimensional Gaussian small-ball density at the origin.
On fixed residual shells this gives uniform integrability. Multiplication
by bounded shell powers of $D$ and summation using arbitrarily high
moments of $D$ give vanishing residual tails. The polynomial endpoint
bound controls exceptional samples of the *trained* network. The
empirical inverse enters only on its good event.

These arguments support the fixed-grid Gaussian coefficient reduction
for ReLU under the endpoint theorem. They do not yield strict positivity
of its signed expectation at every odd $N$, a large-$N$ limit, or a
uniform joint limit. Cubature and bootstrap coverage at selected $N$
measure numerical agreement. [Gaussian reduction](gaussian-limit.md),
[scalar comparison](gaussian_regularity.md), [rare-seed endpoint
bound](endpoint_integrability.md) and [Gaussian numerical tests](gaussian_kink.md).

## Smooth rare-event construction and its Gaussian extension

For the constructed bounded $C^\infty$ activation I checked the support
geometry, exact hyperbolic clock, cancellation of the two growing readouts,
and persistence of the radial gap. The fixed central bump alone gives
a negative radial mean derivative of order $R_k^{-2}$ near $R_k$;
the current band's derivative is $O(\delta_k)$ and all earlier bumps
have the same negative derivative sign. The positive Gaussian
probability lower bound on the disjoint events decays like
$\exp(-C_mR_k^2)$. It cannot offset the gap of order
$\exp(R_k^4)/R_k^2$. This refutes a general *unconditional infinite-time*
finite expected shift under mirroring. Its target values are all
positive, including the two equal values $1/2$.

The same obstruction applies to the original Gaussian regression.
For any sufficiently large $m$ divisible by three, assign a fixed group
of $K=m/3$ independent Gaussian neurons to each node. Use the same
condition on each hidden vector and $|a_{j0}|\le1$. Conditional on
this event, set $A=\sum a_{j0}^2$, $B=\sum b_j^2$, $H=\sum a_{j0}b_j$,
$\bar a=K^{-1}\sum a_{j0}$, $\gamma=\sqrt\tau\,\delta^3$, and
$\kappa_i=\sqrt m y_i/K$. The exact one-node training prediction reads
$$
\sqrt m\, f_i(u)=H\cosh(2u)+(\gamma A+B/\gamma)\sinh(2u)/2.
$$
Here $H/K=\delta\bar a+O_m(\delta^3)$, $B/K=\delta^2(1+O_m(\delta^2))$,
and $|\bar a|\le1$. For sufficiently small $\delta$ the initial prediction
is below $y_i$ and $\gamma A+B/\gamma>2|H|$ uniformly on the event.
The prediction increases strictly from its initial value, so the
clock converges to its unique positive root. Expanding there gives
$$
u_* =\sqrt\tau\,\kappa_i\delta-\sqrt\tau\,\bar a\delta^2+O_m(\delta^3),
\quad
a_{j,\tau}(\infty)=a_{j0}+\kappa_i/\delta-\bar a+O_m(\delta),
\quad
z_{j,\tau}(\infty)-z_{j0}=\tau\kappa_i^2/2+O_m(\delta).
$$
The new order-one readout term $-\bar a$ is common to both learning rates.
Their residual readout difference is still $O_m(\delta)$. The same
bootstrap on the band geometry and radial derivative gives a positive
paired endpoint gap of at least $c_m/(\delta_k R_k^2)$ for all large $k$.
Moreover $X_m=1+O_m(\delta_k)>1/2$ on these events. Their Gaussian
probability still exceeds $c'_m\exp(-C_m R_k^2)$. It follows that
$\mathbb E[(X_m(Y_{1/2}(\infty)-Y_2(\infty)))_+]=\infty$ for any
measurable assignment agreeing with the constructed endpoints. This
concerns a deliberately constructed activation. It leaves the specific
Softplus and GELU experiments and bounds at fixed polynomial observation
horizons intact. [Activation and mirrored construction](smooth_endpoint_counterexample.md)

## Explicit sign test for the Gaussian integrand

At $N=3$ take the mean-zero deficit vector $y-F=(1,-1/2,-1/2)$,
a first Fourier mode. Its scalar forcing is a single exponential
$e^{-\lambda_1t}$. Changing clock gives constant left and right
velocities $u,v=u+s$ over time $T=1/\lambda_1$. For velocities of
the same sign the two branch crossing lengths at clock time $t$ are
$|u|t$ and $|v|t$ with active defects of opposite signs. For
$u>0>v$ the attracting branch receives lengths $ut,-vt$ and selects
gate $g=u/(u-v)$ on the trapped mass; the other branch repels.
The two integrated gate defects at this time are therefore
$D_1=(u+v)t$ and $D_2=(u^2/(u-v)+v)t$. Negating both velocities
exchanges branch signs. Substitution in the projected integrand yields,
in all four sign cases,
$$
 I=\frac{v|v|-u|u|}{4\lambda_1^2}.
$$
For this grid the two orientations at node $i$ correspond to its two
other nodes $l$, with $u=-r_l/6$ and $v=(2r_i-r_l)/6$, where $r=y-F$.
Direct substitution of the three residual values gives
$\sum_i\operatorname{avg}_{l\ne i}(v|v|-u|u|)=5/72$.
Hence $C_{\tau,3}=5\cdot3\, b_{\tau,3}\tau^2/(288\pi\lambda_1^2)$.
For $\tau=1/2,2$ the values are 0.0672491 and 0.218865 respectively.
Their ordering follows already from
$\lambda_{1,1/2}>0.24$, $\lambda_{1,2}<0.55$,
$b_{1/2,3}<1$ and $b_{2,3}>0.94$, using the three-node kernel row.

The coefficient is continuous at this residual. On any fixed compact
time interval all displayed one-sided velocities have strict sign,
and their trajectories are unique for almost every starting coordinate.
Truncation of the exponentially decaying time tail is uniform in a
neighborhood of the residual. A small positive or negative constant
perturbation of $r$ therefore preserves $C_{2,3}-C_{1/2,3}>0$ while
changing the sign of $X=Qr$. By full Gaussian support there are
positive-probability neighborhoods of both signs of
$X(C_{2,3}-C_{1/2,3})$. Pointwise positivity cannot certify positivity
of the Gaussian expectation, already on the three-node grid.
