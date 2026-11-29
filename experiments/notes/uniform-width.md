# A joint grid and width limit for the mirrored network

Consider $y(v)=1+\cos v$, odd $N\to\infty$, mirrored Gaussian pairs, and $\tau\in\{1/2,2\}$. Use $\epsilon=m^{-1/2}$, $\ell=\log(em)$, the grid RMS norm, and its induced operator and row norms. Write $p=bQ_N$, $A^*$ for the initial population Gram divided by $N$, $q^*=pA^*$, $Z=py$, $Y(T)=Q f_T$. Let $L_{\tau,N}^{\rm face}$ denote the one-face single-copy coefficient **divided by $N$**, as in the large-grid calculation. Thus the normalization for the actual network is $(N/\epsilon)(Y-Z)$. This section concerns expectations, and the pathwise statement below centers the empirical static endpoint separately. [Fixed-grid reduction](boundary-limit.md) · [One-face coefficient](large_n.md)

For each fixed $K$, for $C_K N^2\log m\le T\le m^K$ and $N^2\epsilon\sqrt\ell$ sufficiently small, the following bound holds for all sufficiently large odd $N$:

$$\left|\frac{N}{\epsilon}\mathbb E[Y(T)-Z]-L_{\tau,N}^{\rm face}\right|
 \le C_K\big[N^3\epsilon\sqrt\ell+N^2\epsilon\ell+N^{-2}\big]. \tag{1}$$

Constants are uniform over measurable compatible Clarke selections. In particular $m/(N^6\log m)\to\infty$ suffices for $\sqrt m\,S_m(N)/N\to0.539304308606\ldots$ (*). The stronger $m/(N^8\log m)\to\infty$ suffices for $\sqrt m\,S_m(N)-\kappa^{\rm face}(N)\to0$. In both implications the term with $\ell$ tends to zero as well: $m^{-1/2}\log m$ is decreasing for large $m$, so superpolynomial widths cause no problem, and for polynomial widths $\sqrt{\log m}=o(N)$. Both growing-grid implications hold for **unconditional infinite-time endpoints**. The final section controls rare initializations using the grid-dependent endpoint moment. Conditional on the tracking event, (1) itself holds at infinity under its displayed weaker smallness condition. There is no inference here about the critical domain $m\asymp N^2$.

## Uniform residual and resolvent estimates

The hidden Gram alone gives $\lambda_{\min}(A^*)\ge\tau/(4N^2)$. To see this, write $V_k=Q_N(v_l g_l x_l)$ in each of the $2N$ equal angular sectors. The squared adjacent differences sum to $2\sum_i v_i^2/N^2$ since each node changes twice. This is bounded by $4\sum_k\|V_k\|^2$. The angular mean of $\|V_k\|^2$ times $\tau$ is exactly the hidden kernel quadratic form in RMS inner product. Both eigenvalues acting on $y$ are bounded below by a positive absolute constant for large $N$. In particular $\|(A^*)^{-1}y\|$ and $\int_0^\infty\|r^*(t)\|dt$ are bounded independently of $N$, where $r^*=-e^{-A^*t}y$.

Set $B>2\sup_N\int\|r^*\|+1$ and $R=|a|+\|w\|$ at initialization. Up to accumulated residual $B$, parameter movement is at most $C_B\epsilon R$ by the neuron ODE. Define $E_i=\{|w\cdot x_i|\le C_B\epsilon R\}$, enlarging the constant once to cover orthogonal projection onto a face. Averages of any fixed $R^k$ on $E_i$ have expectation $O_k(\epsilon)$ by conditioning on the other Gaussian coordinates. With probability $1-O_D(m^{-D})$ the following hold simultaneously:

* Initial normalized Gram and row errors have norms $\le C_D\epsilon\sqrt\ell$. Each unnormalized entry is an average of independent subexponential pair contributions bounded by $C R^2$; Bernstein's inequality and a union over $O(N^2)$ entries give the stated rate. A max-entry bound on unnormalized entries bounds the normalized operator and row norms.
* The empirical averages of $R^2$ and $R^2\mathbf1_{E_i}$ are bounded by $C_D$ and $C_D\epsilon$ respectively, simultaneously in $i$. For the tube variables truncate at $R\le C_D\sqrt\ell$, with failure probability $O_D(m^{-D})$. They have variance $O(\epsilon)$ and bound $O_D(\ell)$, so their deviation is $O_D(\sqrt{\epsilon\ell/m}+\ell^2/m)=o(\epsilon)$. The same bound applies to the average of $R^2\min(1,C\epsilon R/\|w\|)$, whose expectation and second moment are $O(\epsilon)$ by polar Gaussian integration.

Consequently $\|\delta A\|+\|\delta q\|\le C_D\epsilon$ until accumulated residual $B$, where $\delta$ subtracts the initial empirical value. Each hidden Gram entry changes gate only on one of its two tubes, and the continuous hidden population row involves the bounded radial feature $[w\cdot x_i]_+/\|w\|$. Its change is controlled by the radial variable in the second bullet. Set $d=C_D\epsilon\sqrt\ell$. Duhamel and the spectral gap give

$$\int_0^t\|r-r^*\|\le C N^2 d\int_0^t\|r\|,$$

since $\|A_s-A^*\|\le d$ on the provisional interval. For $C N^2d<1/4$, this precludes reaching $B$. Thus the bound holds to infinity, with its right-hand side at most $\eta=C_D N^2\epsilon\sqrt\ell$. The residual itself decays at least as $C\exp(-ct/N^2)$ because $A_t\succeq c I/N^2$ throughout. All these estimates use the same event for all selections.

Put $p_m=q_0 A_0^{-1}$ and $Z_m=p_m y$ on this event. Then $\|p_m-p\|\le C_D N^2 d$. The population row $e=q_0-pA_0$ is exactly centered. In the expansion of $(p_m-p)y$, the linear term $e(A^*)^{-1}y$ has zero unconditional mean. The remaining term is $-e A_0^{-1}(A_0-A^*)(A^*)^{-1}y$. Both empirical fluctuations have second moment of their norms $O(\epsilon^2)$ independently of $N$: use the Frobenius norm for the normalized matrix and the RMS dual row norm, then sum entrywise variances. Hence the expected static remainder on the event is $O(N^2\epsilon^2)$, and omitting the linear term's exceptional event costs arbitrarily high inverse powers of $m$. The bounded **right-hand vector** $(A^*)^{-1}y$ saves a second $N^2$ factor.

In the projection identity $Y-Z_m=p_m r(T)-\int(\delta q-p_m\delta A)r$, replace $p_m$ by $p$ and $r$ by $r^*$. In units $N/\epsilon$ this costs $O(N\eta)$ by the bounds already proved; $p_m r(T)$ costs an arbitrarily high inverse power of $m$ with a suitable constant in the horizon lower bound. The frozen-residual forcing beyond $T$ is exponentially small in $T$ at a grid-independent rate. Off the event the exact energy estimate bounds $|Y(T)|$ by $C(\sum R_j^2+T)/\sqrt m$, making the exceptional contribution negligible at every stated polynomial horizon. These arguments use $Z_m$ only on the good event.

## Quantitative separation of one-face terms

It suffices to retain the hidden Gram gate changes with each readout fixed at its initial squared magnitude. Here are explicit bounds uniform in the row and column. Write $r_w=\|w\|$ and $U=\cup_i E_i$. On $U^c$ both mirrored branches have fixed masks. Expanding the neuron equations around their initial weights with the *same actual residual*, integrated over its bounded budget, gives first displacements with exactly opposite hidden signs and equal readout signs, with error $O(\epsilon^2R)$. At fixed masks the first variations of smooth pair observables cancel. For $r_w>2C_B\epsilon R$ a common Taylor remainder bound is $C\epsilon^2(R^2+R^3/r_w+R^4/r_w^2)$, using the radial gradient and its next two derivatives in the population row. Its truncated expectation is $O(\epsilon^2\ell)$ by polar integration. The small-radius region $r_w\le2C_B\epsilon R$ has $\mathbb E[R^k\mathbf1]=O_k(\epsilon^2)$ and can be bounded directly by $C R^2$.

On $U$, after removing the pure gate change in the hidden Gram, the differences have absolute value at most $C\epsilon (R^2+R^3/r_w)$ outside the same small-radius region. Conditional on radius and $a$, the angular fraction of $U$ is at most $\min(1,C N\epsilon R/r_w)$. Therefore the expected remainder here is $O(N\epsilon^2\ell)$. For example, radial integration of $R^3/r_w$ against that angular bound above $2C_B\epsilon R$ costs $O(N\epsilon\ell)$. The bounds are common per-neuron envelopes for all entries, so they also bound the expected normalized operator and row remainder at all times. Their contribution to (1) is $O(N^2\epsilon\ell)$.

Let $k=\sum_i\mathbf1_{E_i}$. To separate a single changing node, discard all draws with $k\ge2$ and apply the one-face calculation to the others. Given two normal coordinates the joint density costs $1/|\sin(v_i-v_j)|$. For $N\epsilon$ sufficiently small, the two tube conditions imply $\|w\|\le C N\epsilon |a|$, allowing $R\le C|a|$ on their intersection. Integration of the resulting parallelogram gives

$$\mathbb E[R^p k(k-1)]\le C_p\epsilon^2\sum_{i\ne j}|\sin(v_i-v_j)|^{-1}\le C_p N^2\epsilon^2\log(eN).$$

In the projected observable the unscaled atom from such a draw is bounded by $C R^2 k/N$: expanding the two grid sums against $r^*$ uses $\|r^*\|_\infty\le C e^{-ct}$ and at most $k$ changed gate entries. Each independent-face surrogate obeys the same envelope per face. The total error in (1) from multiple tubes is therefore $O(N^2\epsilon\log(eN))$. In a remaining tube all other gates equal the gates at the orthogonal projection onto the face, since the projection moves the weight by at most the tube thickness.

## Stable terminal comparison without division by small readouts

For each face use $z=(w\cdot x_i)/\epsilon$ and $h=\tau |a(0)|$. The two reference velocities are $\pm h(u+s g)$ with $u=B_t C_i-s/2$, $s=F_i/N$, $B_t=e^{-\lambda_{1,N}t}$, $F_i=e^{-\lambda_{0,N}t}+B_t c_i$, $c_i=\cos v_i$. In the actual single-face tube the equations for $z$ have those velocities plus errors $e_\pm(t)$ satisfying

$$\int|e_\pm(t)|dt \le C R(\epsilon+\eta).$$

Indeed changing the magnitude of the initial readout costs $C\epsilon R\int\|r\|$, and replacing the residual by its reference costs $C|a(0)|\int\|r-r^*\|$. This estimate is uniform even at a zero of the actual coordinate.

For $\tau=1/2,2$, $(2+\tau)/\pi^2>(1+\tau)/8$, and the $O(N^{-2})$ eigenvalue estimates give $\lambda_{0,N}>\lambda_{1,N}$ for all sufficiently large $N$. Hence $|F_i/B_t|\le M_i$. Call a face regular here if $|C_i|>M_i/N$, $M_i=\max(|c_i|,|1+c_i|)$. Both one-sided reference velocities then have common fixed sign and their magnitude ratio in either direction lies in $[1/3,3]$. The map carrying a normal coordinate at time $t$ to its terminal coordinate at any later time $T$ is 3-Lipschitz in the coordinate, uniformly in $t,T,h,N$. On a side with no crossing its derivative is one. For a crossing at time $t_c$ differentiate the two distance integrals at $t_c$; the derivative is the outgoing divided by the incoming speed at $t_c$. The map is continuous at the two thresholds separating these cases, yielding the global bound.

An additive velocity error of integrated size $e$ then changes the terminal coordinate by at most $C e$. To verify this, compose the actual path with the remaining reference flow to $T$. Away from zero the evolution of the reference flow cancels its own incoming velocity and its spatial Lipschitz bound multiplies the error by at most three. Equivalently, compare one short exact step started at the actual point and apply the spatial Lipschitz bound to its endpoint. On the zero set of the actual absolutely continuous coordinate its derivative vanishes almost everywhere. There $|e(t)|$ is at least the smaller magnitude of the two same-sign reference velocities, and the reference step moves at speed at most three times this lower magnitude. These short-step bounds justify integration since the composed path is absolutely continuous on each finite time interval (the velocities are bounded). The conclusion extends to terminal limits by the integrated travel bounds. This argument avoids a sensitivity factor exponential in the training horizon.

Write $G_k=g_+^k+g_-^k-2g_0$ for the two branch defects for an individual label. The terminal identity for $\int[(s/2-u)G_1-sG_2]dt$ involves $(|z_+(T)|-|z_-(T)|)/(2h)$. Using the actual perturbed coordinates adds an error bounded by $\sum_\pm\int |e_\pm|/(2h)$ from differentiating the absolute values. At zero the derivative is zero almost everywhere and the same bound applies for the chosen gates. The terminal comparison thus bounds the per-face difference between actual and ideal projected integrals by $CR(\epsilon+\eta)/h$. This division is harmless after multiplying by the actual kernel prefactor $\tau a(0)^2$, leaving at most $C|a(0)|R(\epsilon+\eta)$. Draws with exactly zero $a(0)$ have zero initial kernel weight. Restrict to the union of actual and ideal crossing tubes for this face, since both gate-defect integrals vanish elsewhere. Both tubes are included in $E_i$. Summing expectations and dividing by $\epsilon$ costs $O(N(\epsilon+\eta))$ in (1).

The complement of the regular faces has $O(1)$ indices per orientation, since $|c_i|\le C/N$ there. The integrated reference speed on each such face is $O(h/N)$ and the actual speed integral is at most $CR(1/N+\epsilon+\eta)$. Thus actual or ideal gate changes require $|w\cdot x_i|\le C\epsilon R(1/N+\epsilon+\eta)$. No release comparison is needed: the time integral of the projected coefficients $|s/2-u|+|s|$ is $O(1/N)$ on that face. The normal Gaussian mass estimate shows that in (1) all exceptional faces together cost $O(N^{-2}+(\epsilon+\eta)/N)$. This term allows arbitrary delay and sliding selections, including selections correlated with other neurons.

## Empirical face measure and normalization

For the surrogate choose a deterministic release rule on every exceptional face, e.g. immediate release to the left when departure is ambiguous. The preceding bound controls its difference from any actual selection. After the replacements, the surrogate is a sum over the independent original triples. It includes both members of each pair with weight $1/2$. Each summed atom before division by $\epsilon$ is bounded by $C R^2 k$ since $\int(|u|+|s|)$ is uniformly bounded on all faces and the integrated defect vanishes outside the corresponding tube. The one- and two-tube estimates give an atom second moment $O(N\epsilon+N^2\epsilon^2\log(eN))$. As there are $m/2$ independent pairs, the scaled surrogate's empirical deviation from its mean is

$$O_p\big(\sqrt{N\epsilon+N^2\epsilon^2\log(eN)}\big).$$

For the coefficient of the expectation, this fluctuation is exactly centered. Removal of the exceptional sample event contributes arbitrarily high inverse powers by Cauchy–Schwarz. In taking the mean of the ideal independent-face atoms, the tangential orientation and $a$ are independent of the normal coordinate. With $z=(w\cdot x_i)/\epsilon$, its density after division by $\epsilon$ is $\varphi(\epsilon z)$. On the support $|z|\le C|a|$, replacing this by $\varphi(0)$ has error $O(\epsilon^2 z^2)$, costing $O(N\epsilon^2)$ after integration. Scaling $z$ by $h$ now recovers $L_{\tau,N}^{\rm face}$ with its $\tau^2/\pi$ coefficient. The estimates give (1). For a typical seed the same proof gives (1)'s error in $O_p$ notation plus the empirical deviation just displayed, **when centered at $Z_m$**: the positive-envelope estimates with bounded expectations give their stated stochastic orders by Markov's inequality. A seed's population-centered shift can still contain a first-order static fluctuation.

The paired conclusion (*) follows by subtracting the slow single-copy coefficient from the fast one and using the large-grid formula. In particular this supplies a jointly growing domain on which the mirrored network has a positive $\Theta(N/\sqrt m)$ deterministic shortfall. Widths near $N^2$ lie outside these estimates. For an ordinary Gaussian initialization the high-frequency part of the random initial residual would enter the budget and the angular velocity comparison; this proof uses the mirrored zero initial function.

## The predecessor horizon along polynomial-width sequences

The same growing-grid limits apply at the original deterministic horizon $H_N=\lceil2\pi^2N^2\log(2\sqrt{12}\,N^{7/2})\rceil$ for polynomial $m$ in the respective width regimes. In fact they apply for $\log m=o(N^2\log N)$ there. To see this, retain the endpoint remainder explicitly instead of bounding it by $e^{-cT/N^2}$ alone. The variable propagator $U(t,s)$ of $\dot v=-A_t v$ satisfies $\|U(t,s)\|\le e^{-g(t-s)}$ with $g=\tau/(8N^2)$, since $d=o(N^{-2})$. Variation of constants acting on the **low-mode reference**, rather than on the entire residual, gives

$$ r(T)=r^*(T)-\int_0^T U(T,s)(A_s-A^*)r^*(s)\,ds,\qquad
 \|r(T)\|\le C(e^{-0.18T}+d e^{-gT}). $$

Here $\|r^*(t)\|\le Ce^{-0.18t}$ for both paired rates and all sufficiently large $N$. Thus the terminal contribution in (1)'s units is at most $C(N\epsilon^{-1}e^{-0.18T}+N\sqrt\ell e^{-gT})$. At $H_N$, $e^{-gH_N}\le C N^{-7\pi^2\tau/8}$, with exponent at least $7\pi^2/16>4.3$. Both contributions, even multiplied by another $N$, vanish for $\log m=o(N^2\log N)$. The high-probability summands still have polynomial horizon, and the excluded-event energy estimate continues to apply. This corollary concerns a jointly growing grid; fixing $N$ and sending $m$ to infinity at $H_N$ retains a nonzero kernel tail.

## Nested initialization events at infinite time

For the two rates and the mirrored target, the geometric speed estimate proves

$$\mathbb E|Y(\infty)|^2\le (1+m)^{K_0}\exp(C_0 N^2\log(2N))\tag{2}$$

with absolute $K_0,C_0$. Its path length bound holds for every selection, has constants at most $\exp[C N^2 \log(2N)]$, and is polynomial of fixed degree in $m$ and $\|\theta(0)\|$. Gaussian norm moments then give (2). [Quantitative endpoint growth](endpoint_growth.md)

Use the same constant residual budget $B$ and enlarged tubes as in the localization argument. On a coarse event $G_c$, require all unnormalized initial Gram entries to differ from their mean by at most $\gamma/N^2$, every empirical $R^2\mathbf 1_{E_i}$ average to be at most $\gamma/N^2$, and the empirical $R^2$ average to be bounded by twice its expectation. Here $\gamma>0$ is a sufficiently small absolute constant depending on $B,\tau$. These variables have uniformly bounded subexponential norm since each is bounded in magnitude by $C R^2$. For $N^2\epsilon=o(1)$ the tube means are below half the threshold, and Bernstein's inequality on the $m/2$ independent Gaussian pairs gives

$$\mathbb P(G_c^c)\le C N^2\exp(-c m/N^4).$$

Until the residual budget is reached, the coarse conditions bound $\sup_t\|A_t-A^*\|\le C_B(\gamma/N^2+\epsilon)$, using an entry's two tubes and the parameter-motion bound. Choosing $\gamma$ small enough for the Duhamel bootstrap prevents exhaustion of the budget forever. Each parameter triple thus remains bounded in norm by twice its initial $R$, so on $G_c$,

$$|Y(\infty)|\le C m^{-1/2}\sum_{j=1}^m R_j^2.$$

One can intersect the fine event above with $G_c$ at negligible probability cost in the stated regime. On $G_c\cap G_f^c$ Cauchy–Schwarz, Gaussian energy moments and the $O_D(m^{-D})$ fine failure probability make the endpoint contribution negligible even in the $N^2/\epsilon$ units of absolute coefficient matching. On $G_c^c$ use (2), giving an upper bound of

$$C N^3 (1+m)^{(K_0+1)/2}\exp\{C_0 N^2\log(2N)/2-c m/(2N^4)\}$$

in these same units. This vanishes faster than any inverse power of $m$ whenever $m/(N^6\log m)\to\infty$. The two-event accounting therefore upgrades the two growing-grid implications of (1) to unconditional infinite-time expectations for the mirrored ReLU networks studied here. Widths on the critical scale remain open.
