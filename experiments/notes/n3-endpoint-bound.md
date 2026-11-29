# Residual stopping error at billion-neuron widths

For the three-node cosine target, a small grid residual bounds the entire remaining change of the circle mean on typical Gaussian initializations of exact gradient flow. The estimate continues through infinite training time and is uniform over measurable Clarke selections. The matched physical step refinements address the separate approximation of that flow. A residual-based bound for an exact flow is conditional when evaluated using the residual of a computed state.

Consider a network of even width $m$ with mirrored Gaussian draws and rate $\tau\in\{1/2,2\}$. The observable $Y$ is the actual circle mean. Write $r$ for the grid residual, $R_t=\|r(t)\|_{\rm RMS}$, and let $T\le H=1027$ be any observation time. The following event depends only on initialization.

- For each node $i$, at least $p m/2$ neurons initially have $|a|\ge1$, radius at least one and orientation within $\pi/12$ of that node. Here $p=e^{-1/2}\Pr(|G|\ge1)/12=0.0160382$ for a standard normal $G$.
- The full parameter vector has Euclidean norm at most $2\sqrt m$.

For each angular sector the count of independent pairs is binomial with mean $mp/2$. The first condition fails with probability at most $3e^{-mp/16}$. For the second, half the squared parameter norm is chi-square with $3m/2$ degrees of freedom. Its upper tail is bounded by $\exp[-(3m/4)(1/3-\log(4/3))]$. Both bounds decay exponentially at these widths.

Let $d=\sqrt{(3/2)\max(1,\tau)H/2}$. Loss dissipation for the squared loss $R_t^2/2$ bounds the Euclidean parameter path length up to $T$ by $d$, since $R_0^2=3/2$. Until the path after $T$ has traveled one additional unit, the distance from the original parameters is at most $d+1$. At any such instant at most $((d+1)/0.2)^2$ neurons can be displaced individually by over $0.2$. Every remaining marked neuron lies strictly in its original single-active-node sector. Its original margins had magnitude at least $\sin(\pi/12)>0.2$, and its readout has magnitude at least $0.8$.

The hidden part of each marked neuron's Gram contributes a positive diagonal entry at its node. All other terms are positive semidefinite. Thus the normalized training Gram has smallest eigenvalue at least
$$
\lambda=\frac{\tau(0.8)^2}{3}
\left(\frac p2-\frac{((d+1)/0.2)^2}{m}\right).
$$
This bound is positive when $m>2((d+1)/0.2)^2/p$, as at all three registered high widths. For an arbitrary measurable Clarke solution the loss identity holds almost everywhere, with the selected gates in the Gram. Let $A_t$ denote that Gram, normalized for the grid RMS inner product. Then $-R'_t=\langle r,A_t r\rangle/R_t$ whenever $R_t>0$, while the squared parameter speed is at most $\max(1,\tau)\langle r,A_t r\rangle$. The remaining path length is therefore at most $R_T\sqrt{\max(1,\tau)/\lambda}$. As soon as this bound is below one, continuation closes the length estimate to infinity. On the resulting ball the Lipschitz constant of $Y=(\pi\sqrt m)^{-1}\sum a_j\|w_j\|$ is at most $(2\sqrt m+d+1)/(\pi\sqrt m)$. In the original coefficient units,
$$
9\sqrt m\,|Y(\infty)-Y(T)|\le
\frac{9}{\pi}(2\sqrt m+d+1)R_T\sqrt{\max(1,\tau)/\lambda}.
$$

For example, at $m=2^{31}$ and RMS $2\times10^{-13}$, the single-copy bound is below $2.6\times10^{-6}$ at either hidden rate, even when using the slow copy's smaller Gram bound together with the faster copy's speed bound. The material scale here is $9\sqrt m$ times the difference of two circle means. The directly measured residual projection and the higher-precision reduction replay check the actual computed endpoints. [Bound calculation](../n3_endpoint_bound.py)
