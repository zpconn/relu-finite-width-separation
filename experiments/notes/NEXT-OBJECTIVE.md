# Next Research Phase (from clean commit 5d52bdc)

The mirrored activation separation (frozen-gate 0.999–1.010, smooth/C^1 0.975–1.045, live ReLU m^{-1/2} with κ(N)/N → 0.5393043), the bounded smooth t = ∞ counterexample, and the signed Gaussian Softplus-2 suppression check are accepted. Keep Lean gated until Objective 1 is resolved.

## Objective 1 (Blocking Gate): Diagnose and Close the N = 3 Calibration Gap
At N = 3, the analytical prediction (1.304715) matches independent nonlinear continuum integration (1.304690), while the held-out finite-network extrapolation up to m = 33,554,432 gave 1.302207 [1.300361, 1.304053] (~0.19% / ~2.7σ low). Determine the exact cause by running three targeted diagnostics in order:

1. **Integrator / sliding-mode chattering bias:** On the highest widths (m ≥ 131,072, including the top extrapolation widths), run a step-halving ladder (h → h/2 → h/4, plus a finer sub-stepped or event-aware check on a representative subset) to test whether explicit Heun chattering across ReLU kinks accounts for the -0.0025 offset.
2. **Subleading finite-width ansatz:** Refit the finite-network scaling curve √(m) S_m using alternative subleading forms (e.g., a + b m^{-γ} with free γ, a + b m^{-1/2} + c m^{-1}, and a + b (log m) m^{-1/2}) and inspect fit residuals and sensitivity to the minimum width included in the fit.
3. **Finite-horizon / double-crossing audit:** Check whether residual tail truncation beyond the stop time or finite-neuron effects (e.g., near-simultaneous crossings or Clarke selection bias) shift the intercept.

**Decision gate:**
- If the 0.19% gap is explained by integrator step bias, horizon truncation, or subleading extrapolation curvature—and the corrected finite-network calibration covers 1.304715 to ≥ 3 significant digits—log the resolution in the precision study and **unlock Objective 4 (Tier 1 Lean)**.
- If a genuine O(m^{-1/2}) discrepancy persists between exact finite-network dynamics and the continuum formula after eliminating numerical/extrapolation error, **STOP before Lean**, pinpoint the missing O(m^{-1/2}) mechanism, and report back.

## Objective 2: Proof Rigor Audit & Unified Narrative
Before locking theorem statements for Lean:

1. **Mirrored ReLU proof audit:** Verify that the proof controls the error between the actual finite-width nonlinear Clarke flow and the continuum boundary-layer integral to o(m^{-1/2}) (including double-crossing measure bounds and multi-neuron feedback), rather than only proving a formal continuum/asymptotic limit. Explicitly flag any gap between the continuum derivation and the full nonlinear finite-network theorem.
2. **Smooth Theorem 1 + bounded counterexample:** Pair the bounded smooth t = ∞ counterexample with the sharpest valid positive O(1/m) theorem (e.g., finite-horizon / high-probability / coercive C^3 conditions) so the smooth boundary is completely airtight.
3. **Mirrored-to-Gaussian bridge:** Add a concise analytical and empirical subsection connecting:
   - The signed Gaussian Softplus-2 suppression result (noting explicitly that a 1024× width increase predicts a 3.125% √(m) S_m ratio under O(1/m), matching the observed 3.25–5.19% envelope with all CIs covering zero).
   - Why unconditional Gaussian ReLU exhibits a larger √(m) S_m than mirrored ReLU (quantifying how nonzero random initial residuals r(0) = f_0 - y amplify boundary-layer crossings).

## Objective 3 (Time-Boxed): Scope the Sharp m ≍ N^2 Threshold
1. **Necessity half (required):** Formalize the sharp m ≫ N^2 necessity corollary directly from κ(N)/N → 0.5393043 > 0 (establishing that m = O(N^2) cannot recover the infinite-width slope c_N up to o(1) relative error).
2. **Sufficiency half (time-boxed diagnostic):** Test whether carrying circle-quadrature cancellation through the moving signed row (q_t - p_τ A_t) cleanly improves the nonlinear width upper bound (toward m = Õ(N^2) or an intermediate polynomial threshold). Do NOT let this stall the milestone: if closing the matching upper bound hits a major new technical bottleneck, document the exact obstruction cleanly and state the matching upper bound as an open problem.

## Objective 4 (Unlocked Only After Objective 1 Passes): Tier 1 Lean 4 Formalization
Reusing the existing CircleFlow / CircleSpectrum / CircleEscape library (zero `sorry`, zero `native_decide`, standard + paranoid kernel replay):

1. **Smooth / frozen-gate parity cancellation:** Exact pathwise O(m^{-1/2}) cancellation under mirrored initialization for C^3 / frozen-gate dynamics.
2. **Bounded smooth counterexample:** Machine-checked proof that the constructed bounded smooth activation violates the O(1/m) infinite-time expectation bound.
3. **1D boundary-layer kink integral:** Formalize the piecewise-constant Clarke ODE / sliding-mode integral lemma producing the non-canceling |a|^3 kink defect and positivity of κ(N) (and certified bounds on κ(3) / asymptotic ratio if cleanly tractable).

**Pause gate:** After Tier 1 compiles and passes full kernel replay + manuscript audit, STOP and report before starting Tier 2 (full multi-neuron nonlinear convergence to κ(N) in Lean).

## Deliverables & Exit Criteria
- Updated manuscript PDF and offline HTML edition with reconciled precision study, audited proofs, and mirrored-to-Gaussian bridge.
- Full solver suite, predecessor replay, Lean Tier 1 kernel replay (if unlocked), and artifact audit passing on a clean git commit.
- Concise summary reporting: (1) root cause and updated N = 3 calibration numbers, (2) status of nonlinear ReLU proof rigor, (3) necessity vs. sufficiency outcome for m ≍ N^2, and (4) Lean Tier 1 status + recommendation on whether Tier 2 is worth pursuing.