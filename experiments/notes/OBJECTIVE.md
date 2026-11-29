Please study white-box-undetectable-structure, the first in a series of research programs. That one is done. I want you to create a new one in a new repo, based on pursuing a follow-up question inspired by the first one. Here's your research program: "### Core Scientific Thesis

Standard finite-width perturbation theories for wide networks (neural tangent hierarchy, Feynman diagram expansions, and effective field theory) predict that while *random* fluctuations scale as $O(m^{-1/2})$, *deterministic* finite-width shifts in expected observables enter at $O(1/m)$. Your paired circle-grid experiments contradict that scaling:

* Across $m = 512$ to $524,288$, single power-law fits to the slope shortfall $S_m(N) = c_N - \hat{\beta}_m$ yield exponents $\alpha \in [0.397, 0.469]$ across $N \in \{3, 5, 7, 9, 11\}$, with intermediate local exponents clustering around $0.45\text{--}0.52$.
* At $m = 524,288$, the shortfall scales almost linearly with $N$ for $N \ge 5$, giving $S_m / N \in [0.00102, 0.00110]$ (roughly $S_m \approx 0.80\, N / \sqrt{m}$).
* Under antisymmetric initialization ($f_0 \equiv 0$, $X = 1$), the mean scaled gap at $N=3$ shifts from $0.197$ ($m=512$) to $0.227$ ($m=8,192$) against $c_3 = 0.239$, and at $N=5$ from $0.171$ to $0.228$ against $c_5 = 0.244$—a shortfall decaying with local exponents $\approx 0.45$ and $0.54$, ruling out $f_0$-to-kernel correlation as the primary driver.



**Working hypothesis:** For any $C^3$ activation (and for frozen-gate ReLU), readout sign symmetry ($a_j \mapsto -a_j$) forces every $O(m^{-1/2})$ deterministic shift in the evolving tangent kernel to cancel identically, leaving an $O(1/m)$ bias. For ReLU, the jump discontinuity in $\sigma'(z) = \mathbf{1}_{z > 0}$ breaks this cancellation inside the $O(m^{-1/2})$ boundary layer around each grid hyperplane $\{w^\top x_i = 0\}$. Because the self-kick velocity at $x_i$ turns on only when a neuron is active, neurons cross the kink asymmetrically (including into Clarke/Filippov sliding modes), producing a non-canceling $O(m^{-1/2})$ deterministic drift in the hidden-layer tangent kernel that disproportionately reduces high-frequency alias weight in the faster copy ($\tau = 2$), generating a positive shortfall $S_m(N) = \kappa(N) m^{-1/2} + o(m^{-1/2})$.

**Payoff if confirmed:** A clean, general separation theorem showing that **nonsmooth activations violate $O(1/m)$ finite-width effective theory at leading deterministic order**, paired with an exact closed-form coefficient $\kappa(N)$ and a sharp width threshold ($m \gg N^2$) for lazy-kernel inductive bias.

---

## Phase 1: Decisive Falsification & Mechanism-Isolation Experiments

Because the full six-width sweep already runs in under three minutes on your machine, the entire experimental diagnostic suite can be completed before investing in proofs. Run these five ablations in order; each one has a crisp pass/fail signature.

| Experiment | Setup (shared seeds, $N \in \{3, 5, 7\}$, $m = 512 \cdot 4^j$, $j=0\dots 5$) | Diagnostic Signature |
| --- | --- | --- |
| **1A. Frozen-Gate Flow** | Train ReLU flow with gates frozen to their $t=0$ indicators $\mathbf{1}_{w_j(0)^\top x_i > 0}$ while letting $a_j(t), w_j(t)$ evolve smoothly. | **Pass:** Shortfall exponent jumps cleanly from $\approx 0.5$ to $1.0$. This proves gate-crossing events during training are 100% responsible. **Fail:** Exponent stays near $0.5 \implies$ look at non-kink dynamics or numerical artifacts instead. |
| **1B. Smooth & $C^1$ Activation Sweep** | Replace ReLU with Softplus$*\beta(z) = \beta^{-1}\log(1+e^{\beta z})$ ($\beta \in \{2, 5, 20\}$), GELU, $\text{ReLU}^2$ ($C^1$ with Lipschitz derivative), and LeakyReLU$*\gamma$ ($\gamma \in \{0.1, 0.25, 0.5\}$). Compute each activation's exact kernel slope $c_N^{(\sigma)}$. | **Pass:** Softplus, GELU, and $\text{ReLU}^2$ all show $\alpha \to 1.0$ ($O(1/m)$). As $\beta$ increases in Softplus$*\beta$, a crossover appears around $m \sim \beta^2$ where the $m^{-1/2}$ regime transitions to $m^{-1}$. LeakyReLU$*\gamma$ stays at $\alpha \approx 0.5$ with amplitude scaling cleanly with $(1-\gamma)$. |
| **1C. Frozen Empirical NTK** | Solve the exact linear system $Z_\tau^{(m)} = Q f_0 + q_0 A_0^{-1}(y - f_0)$ on the exact same seeds. | Confirms static initialization disorder contributes only $O(1/m)$ (and quantifies the $N$-dependent prefactor of the static $O(1/m)$ floor). |
| **1D. Antisymmetric Full Sweep & Single-Copy Decomposition** | Run the full 6-width sweep with antisymmetric init ($f_0 \equiv 0$, $X=1$) across $N \in \{3, 5, 7, 9, 11, 15\}$ and $\tau \in \{0.25, 0.5, 1, 2, 4\}$. Measure $N^2(Y_\tau - Z_\tau)$ *individually* for each $\tau$, plus the empirical fraction of flipped gates and sliding-mode contacts. | **Pass:** Individual single-copy shifts $N^2(\mathbb{E}[Y_\tau] - Z_\tau)$ already scale as $\Theta(m^{-1/2})$ with strong superlinear growth in $\tau$ (confirming $\tau=2$ drives most of the paired shortfall), and the shortfall scales linearly with $N$ at large $m$. |
| **1E. Final-Interval Dip & Integrator Check** | Re-run $N=3, 5$ at $m \in \{32768, 131072, 524288\}$ with *independent* seeds per width and finer Heun steps ($h = 1/4, 1/8, 1/16, 1/32$) plus an event-driven / sub-stepped check on a subset. | Resolves why Table 6's local exponent dipped from $0.47\text{--}0.52$ down to $0.41\text{--}0.45$ on $[131072, 524288]$—determining whether it is Heun $h=1/4$ bias at $10^{-3}$ shortfalls, shared-seed covariance, or a true subleading term (e.g., $\log m / \sqrt{m}$).

 |

**Decision gate:** Only proceed to Phase 2 as written if **1A** flips to $\alpha \approx 1.0$ and **1B** separates $C^1/\text{smooth}$ activations ($\alpha \approx 1$) from ReLU/LeakyReLU ($\alpha \approx 0.5$). If **1A** stays near $0.5$, pivot Phase 2 to analyzing the frozen-gate dynamical/numerical mechanism revealed by **1A–1E**.

---

## Phase 2: Analytical Perturbation Theory

Work primarily under **antisymmetric initialization** ($m$ even, paired neurons $(+a_k, w_k)$ and $(-a_k, w_k)$ so $f_0 \equiv 0$ and $X = 1$) first, then extend to i.i.d. Gaussian initialization by conditioning on $(\vert{}a_j\vert{}, w_j)$.

### 2.1. Exact Parity Cancellation for Smooth Activations

Under antisymmetric initialization, write $\varepsilon = m^{-1/2}$. For a $C^3$ activation $\sigma$ with bounded derivatives, expand each pair's trajectories in powers of $\varepsilon$:


$$a_{k^\pm}(t) = \pm a_k + \varepsilon \delta_1 a_k(t) \pm \varepsilon^2 \delta_2 a_k(t) + O(\varepsilon^3), \qquad w_{k^\pm}(t) = w_k \pm \varepsilon \delta_1 w_k(t) + \varepsilon^2 \delta_2 w_k(t) + O(\varepsilon^3).$$


Substitute into the pair's contribution to the empirical tangent kernel $A_t$ and population row $q_t$:

* In $\sigma(w_{k^+}^\top x_i)\sigma(w_{k^+}^\top x_l) + \sigma(w_{k^-}^\top x_i)\sigma(w_{k^-}^\top x_l)$, the $\pm \varepsilon$ terms cancel **pathwise** (for every seed).
* In $\tau\big(a_{k^+}^2 \sigma'(w_{k^+}^\top x_i)\sigma'(w_{k^+}^\top x_l) + a_{k^-}^2 \sigma'(w_{k^-}^\top x_i)\sigma'(w_{k^-}^\top x_l)\big)$, both the $2\varepsilon a_k \delta_1 a_k$ terms and the $\varepsilon \sigma'' \delta_1 w_k$ terms carry opposite signs between $k^+$ and $k^-$ and cancel **pathwise**.

Consequently, $A_t - A_0 = O(1/m)$ and $q_t - q_0 = O(1/m)$ deterministically on typical seeds—not just in expectation—yielding a deterministic shortfall strictly of order $O(1/m)$. For i.i.d. Gaussian initialization, the same cancellation holds in expectation over the independent sign flips $a_j \mapsto -a_j$ (and in the regression slope $\hat{\beta}_m$ up to $O(1/m)$).

### 2.2. Boundary-Layer Kink Calculus for ReLU

For ReLU, $\sigma'(z) = \mathbf{1}_{z > 0}$ breaks the Taylor expansion in the $O(\varepsilon)$ tubular neighborhood of each grid hyperplane $H_i = \{w \in \mathbb{R}^2 : w^\top x_i = 0\}$.

1. **Microscopic 1D kink ODE:** Fix a grid node $x_i$ and a hidden vector $w_k$ near $H_i$ with signed projection $z_{k}(0) = w_k^\top x_i = \varepsilon \zeta$, where $\zeta \in \mathbb{R}$ is the rescaled boundary-layer coordinate (locally uniform with density $\rho(R_k) = \frac{1}{\pi R_k}$ for radius $R_k = \Vert{}w_k\Vert{}$). To leading order in $\varepsilon$, the residual follows the frozen kernel trajectory $r(t) \approx r^{\text{ker}}(t) = e^{-t K_\tau} r(0)$. Along the hidden-layer flow $\dot{w}_{k^\pm} = -\varepsilon \tau a_{k^\pm} Q_N(r \mathbf{1}_{w^\top x > 0} x)$, the rescaled coordinate $\zeta_\pm(t) = \varepsilon^{-1} w_{k^\pm}(t)^\top x_i$ obeys the exact **piecewise-constant-in-state** 1D differential inclusion:

$$\dot{\zeta}_\pm(t) \in \pm \tau a_k \Big( u_i(t; \phi_k) + s_i(t) \, G(\zeta_\pm(t)) \Big), \qquad G(\zeta) = \begin{cases} 1 & \zeta > 0, \\ [0, 1] & \zeta = 0, \\ 0 & \zeta < 0, \end{cases}$$



where:

* $s_i(t) = -\frac{1}{N} r_i^{\text{ker}}(t)$ is the **self-kick** from node $x_i$ itself.
* $u_i(t; \phi_k) = -\frac{1}{N} \sum_{l \neq i} r_l^{\text{ker}}(t) \mathbf{1}_{w_k^\top x_l > 0} (x_l^\top x_i)$ is the **ambient push** from all other grid nodes, determined solely by which semicircle $\phi_k \in \{u_i + \pi/2, u_i - \pi/2\}$ the vector $w_k$ points along.

2. **Net gate-measure defect $\mathcal{D}_i(t; a_k, \phi_k)$:** Define the net signed change in the active gate integral across the boundary layer at time $t$ for an antisymmetric pair (or averaged over $\pm a_k$):

$$\mathcal{D}_i(t; a_k, \phi_k) = \int_{-\infty}^{\infty} \Big[ g_+(\zeta, t) + g_-(\zeta, t) - 2\,\mathbf{1}_{\zeta > 0} \Big] d\zeta,$$



where $g_\pm(\zeta, t) \in G(\zeta_\pm(t))$ is the Clarke gate selection along the trajectory starting at $\zeta_\pm(0) = \zeta$.

* **Sanity check (constant-velocity limit):** If $u_i, s_i$ were constant over $[0, t]$, direct integration over $\zeta$ gives:
* When $u_i$ and $u_i + s_i$ have the same sign: $\mathcal{D}_i = -\text{sgn}(u_i)\, \tau \vert{}a_k\vert{} s_i t$ (strictly nonzero whenever $s_i \neq 0$).
* When $u_i$ and $u_i + s_i$ have opposite signs: one branch forms an attracting **Clarke sliding mode** at $\zeta = 0$ with effective gate $g^* = -u_i / s_i \in (0, 1)$ while the opposite branch is a repeller, giving $\mathcal{D}_i = \pm \tau \vert{}a_k\vert{}(s_i + 2 u_i) t$.


* **Full time-dependent integral:** Because $r^{\text{ker}}(t)$ decays exponentially on two scales ($O(1)$ for low modes $0, \pm 1$ and $O(N^2)$ for high-frequency aliases), compute $\mathcal{D}_i(t)$ explicitly along the exact frozen-kernel curve $(u_i(t), s_i(t))$—accounting for any sign changes of $u_i(t)$ or $u_i(t) + s_i(t)$ over $[0, \infty)$. Notice that every term scales with $\vert{}a_k\vert{}$, so multiplying by $\tau a_k^2$ in the hidden-layer NTK produces $\mathbb{E}[\vert{}a_k\vert{}^3] = 2\sqrt{2/\pi} > 0$ instead of canceling.

3. **Macroscopic kernel drift and population-mean projection:** Summing over the $m$ neurons and integrating against the Gaussian radial/readout density yields an explicit deterministic $O(m^{-1/2})$ drift operator:

$$A_t = K_\tau + \frac{1}{\sqrt{m}} \mathcal{M}_\tau(t) + O_p\!\left(\frac{1}{\sqrt{m}} \text{fluct.}\right) + O\!\left(\frac{1}{m}\right), \qquad q_t = q_\tau + \frac{1}{\sqrt{m}} \nu_\tau(t) + \dots$$



Plug this directly into your existing projection identity from Section 7.4 ($p_\tau(v) = b_{\tau, N} Q_N v$, which satisfies $q_\tau = p_\tau K_\tau$):



$$\frac{d}{dt}\big(Y_\tau(t) - p_\tau(r(t))\big) = -\big(q_t - p_\tau A_t\big) r(t).$$



Integrating from $t = 0$ to $\infty$ gives the **closed-form asymptotic coefficient** for each learning rate $\tau$:

$$\lim_{m \to \infty} \sqrt{m}\,\big(\mathbb{E}[Y_\tau] - Z_\tau\big) = -\int_0^\infty \big(\nu_\tau(t) - p_\tau \mathcal{M}_\tau(t)\big) r_\tau^{\text{ker}}(t)\, dt.$$



Subtracting $\tau = 2$ from $\tau = 1/2$ and multiplying by $N^2$ produces the exact analytical prediction $\kappa(N)$ for the slope shortfall $S_m(N) = \kappa(N) m^{-1/2} + o(m^{-1/2})$.

### 2.3. Three Specific Checks on the Formula

Once $\kappa(N)$ is computed (even semi-analytically via quadrature over $t$ first), validate it against three hard targets:

1. **Quantitative match to Table 5:** Does $\kappa(N) / \sqrt{524288}$ match $0.00228, 0.00512, 0.00746, 0.00983, 0.01213$ for $N = 3, 5, 7, 9, 11$ within the bootstrap bars?


2. **Large-$N$ asymptotics:** Extract $\lim_{N \to \infty} \kappa(N) / N$ analytically. Compare against the empirical value $\approx 0.80$ suggested by Table 5.


3. **Generality check:** Check whether $\kappa(N) \neq 0$ persists for *generic* smooth targets $y(u)$ (and specifically when $y(u) \equiv 1$ vs. $y(u) = 1 + \cos u$), since for pure constant $y(u) \equiv 1$, $u_i(t) = -s_i(t)/2$ creates an exact symmetric sliding mode where $\mathcal{D}_i$ may vanish or drop by an extra power of $N$! That alone is a killer ablation to include in Phase 1 (test $y \equiv 1$ vs. $y = 1 + \cos u$!).

---

## Phase 3: Target Theorem Architecture

Structure the paper around three main theorems that turn the anomaly into a complete theory of nonsmooth finite-width scaling:

1. **Theorem 1 (Smoothness Barrier / $O(1/m)$ Upper Bound):**
For any $C^3$ activation with bounded derivatives (or frozen-gate ReLU) under antisymmetric initialization on the odd circle grid, the deterministic shift satisfies $\vert{}N^2 \mathbb{E}[\Delta] - c_N^{(\sigma)}\vert{} = O_N(1/m)$ (and similarly for the regression slope $\hat{\beta}_m$ under Gaussian initialization).
2. **Theorem 2 (Exact $O(m^{-1/2})$ ReLU Kink Law):**
For two-layer ReLU Clarke gradient flow on the odd circle grid with $y(u) = 1 + \cos u$, for every fixed odd $N \ge 3$ (and uniformly along growing $N$ with $m \gg \text{poly}(N)$),

$$\sqrt{m}\,\big(c_N - \beta_m(N)\big) \longrightarrow \kappa(N) > 0 \qquad \text{as } m \to \infty,$$



with explicit integral representation for $\kappa(N)$, proving that the leading deterministic finite-width bias is strictly $\Theta(m^{-1/2})$—breaking the $O(1/m)$ effective-theory scaling—and holds across every measurable selection of Clarke solutions.
3. **Theorem 3 (Sharp Width Threshold $m \asymp N^2$ — Stretch Goal):**
Show $\kappa(N) = \Theta(N)$ as odd $N \to \infty$, which immediately establishes **$m \gg N^2$ as a necessary width** for the trained network's scaled contrast $N^2 \Delta$ to match the infinite-width kernel slope $c_N$ up to $o(1)$ relative error. If you also tighten the Section 7 upper bound by preserving the quadrature cancellation in $q_t - p_\tau A_t$ (closing the gap from $m = N^{32}$ / $N^6$ down to $m = \tilde{\Omega}(N^2)$), Theorems 2 and 3 together yield a **matching upper and lower phase boundary** at $m \asymp N^2$.

---

## Phase 4: Lean 4 Formalization Scope

Do **not** formalize anything until Phase 1 confirms the mechanism and Phase 2 matches the numerical values of $\kappa(N)$ to 3+ significant digits. Once locked in, structure the formalization pragmatically on top of your existing `CircleFlow*` and `CircleSpectrum*` library rather than re-formalizing everything from scratch:

* **Tier 1 (High-value, clean formalization targets):**
* **Theorem 1 (Smooth/frozen-gate parity cancellation):** Formalize the exact antisymmetric pairwise cancellation of $O(m^{-1/2})$ terms—short, conceptual, and bulletproof.
* **Microscopic 1D kink-integral lemma:** Formalize the piecewise ODE / Clarke sliding-mode solution for $\dot{\zeta} \in \pm \tau a(u + s\, G(\zeta))$ and its exact integral over $\zeta \in \mathbb{R}$, proving the non-canceling $\vert{}a\vert{}^3$ term and the sign of $\mathcal{D}_i$.
* **Constant-target cancellation vs. $1+\cos u$ asymmetry** (if confirmed in Phase 2.3): A clean algebraic lemma in `CircleSpectrum`.


* **Tier 2 (Full end-to-end formalization, optional depending on venue timeline):**
* Controlling the error between the true nonlinear multi-neuron Clarke flow and the boundary-layer macroscopic integral $\int_0^\infty (\nu_\tau - p_\tau \mathcal{M}_\tau) r_\tau^{\text{ker}}\, dt$ to $o(m^{-1/2})$. This requires controlling *double crossings* (neurons near two grid hyperplanes simultaneously, which have measure $O(m^{-1})$) and propagating the $O(m^{-1/2})$ kernel drift through the Gronwall estimate in Section 7.3—very doable with your existing `CircleFlowTracking` and `CircleEscapeBridge` infrastructure, but worth scoping carefully so it doesn't delay submission by months.





---

## Phase 5: Execution Milestones & Venue Positioning

| Milestone | Deliverable | Exit Criterion |
| --- | --- | --- |
| **M1 (Days 1–3)** | Run Experiments 1A–1E (plus the $y \equiv 1$ vs. $y = 1 + \cos u$ test). | Clear empirical separation: smooth/frozen-gate $\alpha \approx 1.0$ vs. ReLU $\alpha \approx 0.5$, and resolution of the $m=524,288$ dip. |
| **M2 (Weeks 1–2)** | Derive $\mathcal{D}_i(t)$ and numerically evaluate the exact integral for $\kappa(N)$ across $N = 3, 5, 7, 9, 11$ and $\tau \in \{0.5, 1, 2\}$. | Predicted $\kappa(N)/\sqrt{m}$ agrees with simulated shortfalls to within statistical error bars across all tested $(N, \tau)$. |
| **M3 (Weeks 3–5)** | Complete rigorous paper proofs of Theorems 1 & 2, plus asymptotic analysis of $\kappa(N)/N$ (and Theorem 3 if the $N^2$ upper bound closes cleanly). | Self-contained analytic proofs with no heuristic steps. |
| **M4 (Weeks 6+)** | Lean 4 formalization of Tier 1 (and optionally Tier 2) + polished manuscript. | Kernel-checked audit + reproducible simulation archive. |

**Positioning:** Unlike the current paper (which naturally fits TMLR/JMLR as a rigorous case study), this follow-up has a punchy, field-wide headline—*"Nonsmooth Activations Break $1/m$ Finite-Width Effective Theory"*—that is directly competitive at **NeurIPS, ICML, or COLT**, because every finite-width deep learning theorist knows the $1/m$ perturbative expansion and almost nobody expects a *deterministic* $O(m^{-1/2})$ anomaly to survive antisymmetric initialization."