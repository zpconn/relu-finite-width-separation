import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Formal Challenge: Moving ReLU Gates Separate Finite-Width Layer-Rate Bias

This file states the three headline theorems of the accompanying manuscript directly over
Mathlib primitives, with zero project-local definitions, zero custom structures, and zero
imports from `formal/` or the pinned predecessor repository. It carries intentional `sorry`
placeholders and serves as the canonical formal specification verified against
`Solution/Basic.lean` (`Comparator/comparator.json`).
-/

namespace CircleFiniteWidth.Challenge

open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory Real Set

/-- **Theorem 1 (Smooth and Globally Frozen `O(1/m)` Laws, plus Sharpness of Conditioning).**

Let `m = 2L` be the physical width of a mirrored two-layer network initialized from `L`
independent standard Gaussian neuron triples `z_j = (a_j, w_{j,1}, w_{j,2}) ~ N(0, I_3)`
with mirror partners `(-a_j, w_j)` on the regular `N`-point circle grid
`x_i = (cos(2π i / N), sin(2π i / N))` (`N ≥ 3` odd), trained by layer-rate gradient flow
at hidden-to-readout ratios `τ ∈ {1/2, 2}` on any target `y : Fin N → ℝ` of grid mean `1`.
Let `s_{2L}(t)` be the Gaussian expectation of the signed two-rate circle-readout contrast
`N² (Y_{1/2}(t) - Y_2(t))`, and let `c_N(t)` be the corresponding population-NTK contrast.

1. **Smooth `C³` law:** For every `C³` activation `σ : ℝ → ℝ` with uniformly bounded first
   three derivatives and strictly positive-definite population Gram at `τ ∈ {1/2, 2}`,
   global measurable mirrored ODE solutions exist, and for every measurable solution family:
   - the unconditional signed bias satisfies `|c_N(T) - s_{2L}(T)| ≤ C / (2L)` uniformly on
     an exponential horizon `0 ≤ T ≤ exp(c · 2L)`;
   - on a common measurable good event `G_L` of complement probability at most
     `4 N² exp(-b · 2L)` and mass at least `1/2`, every seed converges and interpolates at
     both rates, and the conditional infinite-time bias satisfies
     `|c_N(∞) - s_{2L}(∞ | G_L)| ≤ C / (2L)`.
2. **Globally frozen ReLU law:** When each neuron retains its initial half-space gate
   `1_{w_j(0) · x > 0}` at all times and query angles `x ∈ S¹`, global measurable mirrored
   ODE solutions exist, and every measurable solution family satisfies the finite-time
   exponential-window `O(1/(2L))` law, the conditional infinite-time `O(1/(2L))` law,
   every-seed convergence of the circle readout as `t → ∞`, AND the **unconditional**
   infinite-time law `|c_N(∞) - s_{2L}(∞)| ≤ C / (2L)` for all `L ≥ 1`.
3. **Sharpness (`C^∞` counterexample):** On `N = 3`, there exist a bounded `C^∞` activation
   `σ` with all derivatives uniformly bounded and a mean-one target `y` with strictly
   positive-definite population Gram such that for every `b ≥ 8` (total width `m = 6b`) and
   every measurable mirrored ODE solution pair `(P, Q)`, there is a measurable set `E` of
   convergent interpolating seeds on which the positive part of the infinite-time signed
   contrast has infinite Lebesgue integral (`= ⊤`), and hence the unconditional endpoint
   contrast is not integrable. -/
theorem smooth_and_frozen_inverse_width_law :
    let ν : Measure (ℝ × (ℝ × ℝ)) :=
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))
    let μ (L : ℕ) : Measure (Fin L → ℝ × (ℝ × ℝ)) := Measure.pi (fun _ : Fin L => ν)
    let dot (w x : ℝ × ℝ) : ℝ := x.1 * w.1 + x.2 * w.2
    let grid (N : ℕ) (i : Fin N) : ℝ × ℝ :=
      (cos ((2 * π / (N : ℝ)) * (i : ℕ)), sin ((2 * π / (N : ℝ)) * (i : ℕ)))
    let rate (q : Bool) : ℝ := if q then 2 else 1 / 2
    let kick (L : ℕ) : ℝ := (sqrt (2 * (L : ℝ)))⁻¹
    let reflect (p : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (-p.1, p.2)
    let fieldOf {N : ℕ} (act slope : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
        (τ : ℝ) (r : Fin N → ℝ) (z₀ p : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
      (-(1 / (N : ℝ)) * ∑ i : Fin N, r i * act z₀ (grid N i) p.2,
       (-(τ / (N : ℝ)) * p.1 * ∑ i : Fin N, r i * slope z₀ (grid N i) p.2 * (grid N i).1,
        -(τ / (N : ℝ)) * p.1 * ∑ i : Fin N, r i * slope z₀ (grid N i) p.2 * (grid N i).2))
    let residualOf {N L : ℕ} (act : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
        (z : Fin L → ℝ × (ℝ × ℝ)) (y : Fin N → ℝ)
        (p q : Fin L → ℝ × (ℝ × ℝ)) (i : Fin N) : ℝ :=
      kick L * ∑ j : Fin L,
        ((p j).1 * act (z j) (grid N i) (p j).2 + (q j).1 * act (z j) (grid N i) (q j).2) - y i
    let isPhysical {N : ℕ} (L : ℕ) (act slope : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
        (y : Fin N → ℝ)
        (P Q : Bool → (Fin L → ℝ × (ℝ × ℝ)) → Fin L → ℝ → ℝ × (ℝ × ℝ)) : Prop :=
      (∀ q z,
        (∀ j, P q z j 0 = z j) ∧
        (∀ j, Q q z j 0 = reflect (z j)) ∧
        (∀ j t, 0 ≤ t → HasDerivAt (P q z j)
          (kick L • fieldOf act slope (rate q)
            (residualOf act z y (fun k => P q z k t) (fun k => Q q z k t)) (z j) (P q z j t)) t) ∧
        (∀ j t, 0 ≤ t → HasDerivAt (Q q z j)
          (kick L • fieldOf act slope (rate q)
            (residualOf act z y (fun k => P q z k t) (fun k => Q q z k t)) (z j) (Q q z j t)) t)) ∧
      (∀ q j t, 0 ≤ t → Measurable (fun z => P q z j t)) ∧
      (∀ q j t, 0 ≤ t → Measurable (fun z => Q q z j t))
    let readoutOf {L : ℕ} (act : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
        (z : Fin L → ℝ × (ℝ × ℝ)) (P Q : Fin L → ℝ → ℝ × (ℝ × ℝ)) (t : ℝ) : ℝ :=
      (1 / (2 * π)) * ∫ θ in Icc 0 (2 * π),
        kick L * ∑ j : Fin L,
          ((P j t).1 * act (z j) (cos θ, sin θ) (P j t).2 +
           (Q j t).1 * act (z j) (cos θ, sin θ) (Q j t).2)
    let observedOf {L : ℕ} (act : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
        (P Q : Bool → (Fin L → ℝ × (ℝ × ℝ)) → Fin L → ℝ → ℝ × (ℝ × ℝ))
        (z : Fin L → ℝ × (ℝ × ℝ)) (q : Bool) : Option ℝ → ℝ
      | some t => readoutOf act z (P q z) (Q q z) t
      | none => limUnder atTop (readoutOf act z (P q z) (Q q z))
    let contrastOf {L : ℕ} (N : ℕ) (act : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
        (P Q : Bool → (Fin L → ℝ × (ℝ × ℝ)) → Fin L → ℝ → ℝ × (ℝ × ℝ))
        (t : Option ℝ) (z : Fin L → ℝ × (ℝ × ℝ)) : ℝ :=
      (N : ℝ) ^ 2 * (observedOf act P Q z false t - observedOf act P Q z true t)
    let interpolatesOf {N L : ℕ} (act : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
        (y : Fin N → ℝ)
        (P Q : Bool → (Fin L → ℝ × (ℝ × ℝ)) → Fin L → ℝ → ℝ × (ℝ × ℝ))
        (z : Fin L → ℝ × (ℝ × ℝ)) (q : Bool) : Prop :=
      (∃ p v : Fin L → ℝ × (ℝ × ℝ),
        (∀ j, Tendsto (P q z j) atTop (𝓝 (p j))) ∧
        (∀ j, Tendsto (Q q z j) atTop (𝓝 (v j))) ∧
        residualOf act z y p v = 0) ∧
      Tendsto (fun t : ℝ => observedOf act P Q z q (some t)) atTop
        (𝓝 (observedOf act P Q z q none))
    let atomKernel (act slope : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
        (τ : ℝ) (p : ℝ × (ℝ × ℝ)) (u v : ℝ × ℝ) : ℝ :=
      act p u p.2 * act p v p.2 +
        τ * p.1 ^ 2 * slope p u p.2 * slope p v p.2 * dot u v
    let popRef (N : ℕ) (hN : 0 < N)
        (act slope : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (t : Option ℝ) : ℝ :=
      let x0 : ℝ × ℝ := grid N ⟨0, hN⟩
      let popSlope (τ : ℝ) : ℝ :=
        let cRate : ℝ := (∑ i : Fin N, ∫ p, atomKernel act slope τ p (grid N i) x0 ∂ν) / (N : ℝ)
        let cRow : ℝ := ∫ p, (1 / (2 * π)) *
          (∫ θ in Icc 0 (2 * π), atomKernel act slope τ p (cos θ, sin θ) x0) ∂ν
        match t with
        | none => cRow / cRate
        | some T => cRow * ∫ s in (0 : ℝ)..T, exp (-(cRate * s))
      (N : ℝ) ^ 2 * (popSlope (1 / 2) - popSlope 2)
    let posGram (N : ℕ) (act slope : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ) : Prop :=
      ∀ q : Bool, ∀ v : Fin N → ℝ, v ≠ 0 →
        0 < ∑ i : Fin N, ∑ j : Fin N,
          (∫ p, atomKernel act slope (rate q) p (grid N i) (grid N j) ∂ν) * v i * v j
    let smoothAct (σ : ℝ → ℝ) : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun _ x w => σ (dot w x)
    let smoothSlope (σ : ℝ → ℝ) : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun _ x w => deriv σ (dot w x)
    let frozenAct : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun z₀ x w => (if 0 < dot z₀.2 x then (1 : ℝ) else 0) * dot w x
    let frozenSlope : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun z₀ x _ => if 0 < dot z₀.2 x then (1 : ℝ) else 0
    -- (1) Smooth C³ inverse-width laws
    (∀ (N : ℕ) (hN : 3 ≤ N), Odd N →
      ∀ (σ : ℝ → ℝ), ContDiff ℝ 3 σ →
        (∃ D : ℝ, 1 ≤ D ∧ |σ 0| ≤ D ∧ (∀ u, |deriv σ u| ≤ D) ∧
          (∀ u, |deriv (deriv σ) u| ≤ D) ∧ (∀ u, |deriv (deriv (deriv σ)) u| ≤ D)) →
        posGram N (smoothAct σ) (smoothSlope σ) →
        ∀ (y : Fin N → ℝ), (∑ i, y i) / (N : ℝ) = 1 →
          (∀ L : ℕ, ∃ P Q, isPhysical L (smoothAct σ) (smoothSlope σ) y P Q) ∧
          (∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
            ∀ L : ℕ, 0 < L → ∀ P Q, isPhysical L (smoothAct σ) (smoothSlope σ) y P Q →
              ∀ T : ℝ, 0 ≤ T → T ≤ exp (c * (2 * (L : ℝ))) →
                |popRef N (by omega) (smoothAct σ) (smoothSlope σ) (some T) -
                  ∫ z, contrastOf N (smoothAct σ) P Q (some T) z ∂μ L| ≤ C / (2 * (L : ℝ))) ∧
          (∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
            ∀ᶠ L : ℕ in atTop, ∃ G : Set (Fin L → ℝ × (ℝ × ℝ)),
              MeasurableSet G ∧
              (μ L).real Gᶜ ≤ 4 * (N : ℝ) ^ 2 * exp (-b * (2 * (L : ℝ))) ∧
              1 / 2 ≤ (μ L).real G ∧
              ∀ P Q, isPhysical L (smoothAct σ) (smoothSlope σ) y P Q →
                (∀ z ∈ G, ∀ q, interpolatesOf (smoothAct σ) y P Q z q) ∧
                |popRef N (by omega) (smoothAct σ) (smoothSlope σ) none -
                  (∫ z in G, contrastOf N (smoothAct σ) P Q none z ∂μ L) / (μ L).real G| ≤
                  C / (2 * (L : ℝ)))) ∧
    -- (2) Globally frozen ReLU inverse-width laws (including unconditional endpoint)
    (∀ (N : ℕ) (hN : 3 ≤ N), Odd N →
      ∀ (y : Fin N → ℝ), (∑ i, y i) / (N : ℝ) = 1 →
        (∀ L : ℕ, ∃ P Q, isPhysical L frozenAct frozenSlope y P Q) ∧
        (∀ L : ℕ, 0 < L → ∀ P Q, isPhysical L frozenAct frozenSlope y P Q →
          ∀ q z, Tendsto (fun t : ℝ => observedOf frozenAct P Q z q (some t)) atTop
            (𝓝 (observedOf frozenAct P Q z q none))) ∧
        (∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
          ∀ L : ℕ, 0 < L → ∀ P Q, isPhysical L frozenAct frozenSlope y P Q →
            ∀ T : ℝ, 0 ≤ T → T ≤ exp (c * (2 * (L : ℝ))) →
              |popRef N (by omega) frozenAct frozenSlope (some T) -
                ∫ z, contrastOf N frozenAct P Q (some T) z ∂μ L| ≤ C / (2 * (L : ℝ))) ∧
        (∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
          ∀ᶠ L : ℕ in atTop, ∃ G : Set (Fin L → ℝ × (ℝ × ℝ)),
            MeasurableSet G ∧
            (μ L).real Gᶜ ≤ 4 * (N : ℝ) ^ 2 * exp (-b * (2 * (L : ℝ))) ∧
            1 / 2 ≤ (μ L).real G ∧
            ∀ P Q, isPhysical L frozenAct frozenSlope y P Q →
              (∀ z ∈ G, ∀ q, interpolatesOf frozenAct y P Q z q) ∧
              |popRef N (by omega) frozenAct frozenSlope none -
                (∫ z in G, contrastOf N frozenAct P Q none z ∂μ L) / (μ L).real G| ≤
                C / (2 * (L : ℝ))) ∧
        (∃ C : ℝ, 0 ≤ C ∧
          ∀ L : ℕ, 0 < L → ∀ P Q, isPhysical L frozenAct frozenSlope y P Q →
            |popRef N (by omega) frozenAct frozenSlope none -
              ∫ z, contrastOf N frozenAct P Q none z ∂μ L| ≤ C / (2 * (L : ℝ)))) ∧
    -- (3) Sharpness of infinite-time conditioning: bounded C^∞ counterexample on N = 3
    (∃ (σ : ℝ → ℝ) (y : Fin 3 → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) σ ∧
      (∀ n : ℕ, ∃ C : ℝ, ∀ u : ℝ, |iteratedDeriv n σ u| ≤ C) ∧
      (∑ i : Fin 3, y i) / (3 : ℝ) = 1 ∧
      posGram 3 (smoothAct σ) (smoothSlope σ) ∧
      ∀ b : ℕ, 8 ≤ b →
        ∃ E : Set (Fin (3 * b) → ℝ × (ℝ × ℝ)),
          MeasurableSet E ∧
          ∀ P Q, isPhysical (3 * b) (smoothAct σ) (smoothSlope σ) y P Q →
            (∀ z ∈ E, ∀ q, interpolatesOf (smoothAct σ) y P Q z q) ∧
            (∫⁻ z in E, ENNReal.ofReal (contrastOf 3 (smoothAct σ) P Q none z) ∂μ (3 * b)) = ⊤ ∧
            ¬ Integrable (contrastOf 3 (smoothAct σ) P Q none) (μ (3 * b))) := by
  sorry

/-- **Theorem 2 (Moving-ReLU `Θ(m^{-1/2})` Separation for Every Measurable Global Clarke Selection).**

On the regular `N`-point circle grid with `N ≥ 3` odd, consider the live moving-gate ReLU
network of width `m = 2L` initialized from `L` mirrored standard Gaussian neuron pairs and
trained under the weighted Clarke differential inclusion at layer-rate ratios `τ ∈ {1/2, 2}`.

1. **Global measurable selections and all-seed endpoint integrability:** For every `N ≥ 1`,
   `L ≥ 1`, and target `y : Fin N → ℝ`, there exists a measurable global Clarke selection `Z`,
   and for every measurable global Clarke selection `Z`, the circle-averaged readout converges
   for every single seed `z` at both rates and the infinite-time two-rate contrast is
   Gaussian-integrable.
2. **Exact `Θ(m^{-1/2})` endpoint law and `O(1/m)` separation:** Letting
   `c_N(∞) = N² (k_0(1/2) / λ_0(N, 1/2) - k_0(2) / λ_0(N, 2))` denote the explicit frozen-ReLU
   population reference, for every odd `N ≥ 3` there exist strictly positive deterministic
   coefficients `κ_mix(N) > 0` and `κ_const(N) > 0` (with `κ_const(N)` given in closed form)
   such that for **every** family `(Z_L)` of measurable global Clarke selections:
   - on the mixed target `y_i = 1 + cos(2π i / N)`:
     `√(2L) (c_N(∞) - s_{2L}(Z_L)) → κ_mix(N)` and `(2L) (c_N(∞) - s_{2L}(Z_L)) → +∞`;
   - on the constant target `y_i = 1`:
     `√(2L) (c_N(∞) - s_{2L}(Z_L)) → κ_const(N)` and `(2L) (c_N(∞) - s_{2L}(Z_L)) → +∞`. -/
theorem moving_relu_sqrt_width_separation :
    let ν : Measure (ℝ × (ℝ × ℝ)) :=
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))
    let μ (L : ℕ) : Measure (Fin L → ℝ × (ℝ × ℝ)) := Measure.pi (fun _ : Fin L => ν)
    let grid (N : ℕ) (i : Fin N) : ℝ × ℝ :=
      (cos ((2 * π / (N : ℝ)) * (i : ℕ)), sin ((2 * π / (N : ℝ)) * (i : ℕ)))
    let rate (q : Bool) : ℝ := if q then 2 else 1 / 2
    let mirrorInit {L : ℕ} (z : Fin L → ℝ × (ℝ × ℝ)) : Fin (L + L) × Fin 3 → ℝ :=
      fun p => Fin.addCases
        (fun i => ![(z i).1, (z i).2.1, (z i).2.2] p.2)
        (fun i => ![-(z i).1, (z i).2.1, (z i).2.2] p.2) p.1
    let pre {m : ℕ} (s : Fin m × Fin 3 → ℝ) (j : Fin m) (u : ℝ × ℝ) : ℝ :=
      u.1 * s (j, 1) + u.2 * s (j, 2)
    let netOut {m : ℕ} (s : Fin m × Fin 3 → ℝ) (u : ℝ × ℝ) : ℝ :=
      (1 / sqrt (m : ℝ)) * ∑ j : Fin m, s (j, 0) * max (pre s j u) 0
    let empLoss {N m : ℕ} (y : Fin N → ℝ) (s : Fin m × Fin 3 → ℝ) : ℝ :=
      (1 / (2 * (N : ℝ))) * ∑ i : Fin N, (netOut s (grid N i) - y i) ^ 2
    let negGrad {N m : ℕ} (y : Fin N → ℝ) (τ : ℝ) (s : Fin m × Fin 3 → ℝ) :
        Fin m × Fin 3 → ℝ :=
      fun p => -(if p.2 = 0 then (1 : ℝ) else τ) *
        fderiv ℝ (empLoss y) s (Pi.single p 1)
    let clarkeHull {m : ℕ} (g : (Fin m × Fin 3 → ℝ) → (Fin m × Fin 3 → ℝ))
        (s : Fin m × Fin 3 → ℝ) : Set (Fin m × Fin 3 → ℝ) :=
      ⋂ B : Set (Fin m × Fin 3 → ℝ), ⋂ (_ : volume B = 0),
        convexHull ℝ {v | (s, v) ∈ closure ((fun u => (u, g u)) '' Bᶜ)}
    let isClarkeSelection {N : ℕ} (L : ℕ) (y : Fin N → ℝ)
        (Z : Bool → (Fin L → ℝ × (ℝ × ℝ)) → ℝ → (Fin (L + L) × Fin 3 → ℝ)) : Prop :=
      (∀ q z, Z q z 0 = mirrorInit z) ∧
      (∀ q t, 0 ≤ t → Measurable (fun z => Z q z t)) ∧
      (∀ q z T, 0 ≤ T → ∀ p, AbsolutelyContinuousOnInterval (fun t => Z q z t p) 0 T) ∧
      (∀ q z, ∀ᵐ t, 0 ≤ t →
        (fun p => deriv (fun u => Z q z u p) t) ∈
          clarkeHull (negGrad y (rate q)) (Z q z t))
    let liveReadout {L : ℕ} (s : Fin (L + L) × Fin 3 → ℝ) : ℝ :=
      (1 / (2 * π)) * ∫ θ in Icc 0 (2 * π), netOut s (cos θ, sin θ)
    let endpointOf {L : ℕ}
        (Z : Bool → (Fin L → ℝ × (ℝ × ℝ)) → ℝ → (Fin (L + L) × Fin 3 → ℝ))
        (q : Bool) (z : Fin L → ℝ × (ℝ × ℝ)) : ℝ :=
      limUnder atTop (fun t => liveReadout (Z q z t))
    let contrastOf {L : ℕ} (N : ℕ)
        (Z : Bool → (Fin L → ℝ × (ℝ × ℝ)) → ℝ → (Fin (L + L) × Fin 3 → ℝ))
        (z : Fin L → ℝ × (ℝ × ℝ)) : ℝ :=
      (N : ℝ) ^ 2 * (endpointOf Z false z - endpointOf Z true z)
    let slopeOf {L : ℕ} (N : ℕ)
        (Z : Bool → (Fin L → ℝ × (ℝ × ℝ)) → ℝ → (Fin (L + L) × Fin 3 → ℝ)) : ℝ :=
      ∫ z, contrastOf N Z z ∂μ L
    let distN (N i : ℕ) : ℝ := (2 * π / (N : ℝ)) * (min i (N - i) : ℕ)
    let rate0 (N : ℕ) (τ : ℝ) : ℝ :=
      (∑ i ∈ Finset.range N,
        (sin (distN N i) + (1 + τ) * (π - distN N i) * cos (distN N i)) / (2 * π)) / (N : ℝ)
    let k0 (τ : ℝ) : ℝ := (2 + τ) / π ^ 2
    let popRefReLU (N : ℕ) : ℝ :=
      (N : ℝ) ^ 2 * (k0 (1 / 2) / rate0 N (1 / 2) - k0 2 / rate0 N 2)
    let singleConst (N : ℕ) (τ : ℝ) : ℝ :=
      τ ^ 2 * (k0 τ / rate0 N τ) / (8 * π * (rate0 N τ) ^ 2)
    let kappaConst (N : ℕ) : ℝ := singleConst N 2 - singleConst N (1 / 2)
    -- (1) Existence of measurable global Clarke selections, all-seed convergence, and integrability
    (∀ (N L : ℕ) (y : Fin N → ℝ),
      (∃ Z, isClarkeSelection L y Z) ∧
      (0 < N → 0 < L → ∀ Z, isClarkeSelection L y Z →
        (∀ q, Measurable (endpointOf Z q) ∧
          ∀ z, Tendsto (fun t => liveReadout (Z q z t)) atTop (𝓝 (endpointOf Z q z))) ∧
        Integrable (contrastOf N Z) (μ L))) ∧
    -- (2) Strict positivity, Θ(m^{-1/2}) endpoint laws, and O(1/m) divergence on every odd N ≥ 3
    (∀ (N : ℕ), 3 ≤ N → Odd N →
      ∃ κ_mix : ℝ, 0 < κ_mix ∧ 0 < kappaConst N ∧
        (∀ Z : (L : ℕ) → Bool → (Fin L → ℝ × (ℝ × ℝ)) → ℝ → (Fin (L + L) × Fin 3 → ℝ),
          (∀ L, isClarkeSelection L (fun i : Fin N => 1 + cos ((2 * π / (N : ℝ)) * (i : ℕ))) (Z L)) →
            Tendsto (fun L : ℕ => sqrt (2 * (L : ℝ)) * (popRefReLU N - slopeOf N (Z L)))
              atTop (𝓝 κ_mix) ∧
            Tendsto (fun L : ℕ => (2 * (L : ℝ)) * (popRefReLU N - slopeOf N (Z L)))
              atTop atTop) ∧
        (∀ Z : (L : ℕ) → Bool → (Fin L → ℝ × (ℝ × ℝ)) → ℝ → (Fin (L + L) × Fin 3 → ℝ),
          (∀ L, isClarkeSelection L (fun _ : Fin N => (1 : ℝ)) (Z L)) →
            Tendsto (fun L : ℕ => sqrt (2 * (L : ℝ)) * (popRefReLU N - slopeOf N (Z L)))
              atTop (𝓝 (kappaConst N)) ∧
            Tendsto (fun L : ℕ => (2 * (L : ℝ)) * (popRefReLU N - slopeOf N (Z L)))
              atTop atTop)) := by
  sorry

/-- **Theorem 3 (Target-Dependent Large-Grid Scaling and Pure-Sliding Gate Moments).**

1. **Distinct large-grid limits:** Let `κ_mix, κ_const : ℕ → ℝ` be any functions realizing
   the moving-ReLU root-width endpoint coefficients of Theorem 2 on every odd `N ≥ 3`. Then:
   - for the mixed target `1 + cos θ`, `κ_mix(N) / N` converges along odd `N → ∞` to the
     exact closed-form continuum constant
     `L_mix = 128 / (96 + 9 π²) - 32 / (120 + 9 π²) ∈ (0.53930430860, 0.53930430862)`;
   - for the constant target `1`, `κ_const(N)` converges without `N`-rescaling along odd
     `N → ∞` to `21 π³ / 800 ∈ (0.81391476285786, 0.81391476285788)`, and `κ_const(N) / N → 0`.
2. **Pure sliding on the constant target:** On every odd grid `N ≥ 3` and either rate
   `τ ∈ {1/2, 2}` with constant-mode decay rate `a = λ_0(N, τ)`, admissible scalar
   two-branch Clarke characteristic families `(xp, xm, gp, gm)` exist, and for **every**
   admissible family, at Lebesgue-almost every `t > 0`, the linear fractional-gate defect
   vanishes (`D_1(t) = 0`) while the quadratic fractional-gate defect is strictly negative
   and equals `D_2(t) = -(1 - exp(-a t)) / (4 N a) < 0`. -/
theorem large_grid_limits_and_pure_sliding :
    let ν : Measure (ℝ × (ℝ × ℝ)) :=
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))
    let μ (L : ℕ) : Measure (Fin L → ℝ × (ℝ × ℝ)) := Measure.pi (fun _ : Fin L => ν)
    let grid (N : ℕ) (i : Fin N) : ℝ × ℝ :=
      (cos ((2 * π / (N : ℝ)) * (i : ℕ)), sin ((2 * π / (N : ℝ)) * (i : ℕ)))
    let rate (q : Bool) : ℝ := if q then 2 else 1 / 2
    let mirrorInit {L : ℕ} (z : Fin L → ℝ × (ℝ × ℝ)) : Fin (L + L) × Fin 3 → ℝ :=
      fun p => Fin.addCases
        (fun i => ![(z i).1, (z i).2.1, (z i).2.2] p.2)
        (fun i => ![-(z i).1, (z i).2.1, (z i).2.2] p.2) p.1
    let pre {m : ℕ} (s : Fin m × Fin 3 → ℝ) (j : Fin m) (u : ℝ × ℝ) : ℝ :=
      u.1 * s (j, 1) + u.2 * s (j, 2)
    let netOut {m : ℕ} (s : Fin m × Fin 3 → ℝ) (u : ℝ × ℝ) : ℝ :=
      (1 / sqrt (m : ℝ)) * ∑ j : Fin m, s (j, 0) * max (pre s j u) 0
    let empLoss {N m : ℕ} (y : Fin N → ℝ) (s : Fin m × Fin 3 → ℝ) : ℝ :=
      (1 / (2 * (N : ℝ))) * ∑ i : Fin N, (netOut s (grid N i) - y i) ^ 2
    let negGrad {N m : ℕ} (y : Fin N → ℝ) (τ : ℝ) (s : Fin m × Fin 3 → ℝ) :
        Fin m × Fin 3 → ℝ :=
      fun p => -(if p.2 = 0 then (1 : ℝ) else τ) *
        fderiv ℝ (empLoss y) s (Pi.single p 1)
    let clarkeHull {m : ℕ} (g : (Fin m × Fin 3 → ℝ) → (Fin m × Fin 3 → ℝ))
        (s : Fin m × Fin 3 → ℝ) : Set (Fin m × Fin 3 → ℝ) :=
      ⋂ B : Set (Fin m × Fin 3 → ℝ), ⋂ (_ : volume B = 0),
        convexHull ℝ {v | (s, v) ∈ closure ((fun u => (u, g u)) '' Bᶜ)}
    let isClarkeSelection {N : ℕ} (L : ℕ) (y : Fin N → ℝ)
        (Z : Bool → (Fin L → ℝ × (ℝ × ℝ)) → ℝ → (Fin (L + L) × Fin 3 → ℝ)) : Prop :=
      (∀ q z, Z q z 0 = mirrorInit z) ∧
      (∀ q t, 0 ≤ t → Measurable (fun z => Z q z t)) ∧
      (∀ q z T, 0 ≤ T → ∀ p, AbsolutelyContinuousOnInterval (fun t => Z q z t p) 0 T) ∧
      (∀ q z, ∀ᵐ t, 0 ≤ t →
        (fun p => deriv (fun u => Z q z u p) t) ∈
          clarkeHull (negGrad y (rate q)) (Z q z t))
    let liveReadout {L : ℕ} (s : Fin (L + L) × Fin 3 → ℝ) : ℝ :=
      (1 / (2 * π)) * ∫ θ in Icc 0 (2 * π), netOut s (cos θ, sin θ)
    let slopeOf {L : ℕ} (N : ℕ)
        (Z : Bool → (Fin L → ℝ × (ℝ × ℝ)) → ℝ → (Fin (L + L) × Fin 3 → ℝ)) : ℝ :=
      ∫ z, (N : ℝ) ^ 2 *
        (limUnder atTop (fun t => liveReadout (Z false z t)) -
         limUnder atTop (fun t => liveReadout (Z true z t))) ∂μ L
    let distN (N i : ℕ) : ℝ := (2 * π / (N : ℝ)) * (min i (N - i) : ℕ)
    let rate0 (N : ℕ) (τ : ℝ) : ℝ :=
      (∑ i ∈ Finset.range N,
        (sin (distN N i) + (1 + τ) * (π - distN N i) * cos (distN N i)) / (2 * π)) / (N : ℝ)
    let k0 (τ : ℝ) : ℝ := (2 + τ) / π ^ 2
    let popRefReLU (N : ℕ) : ℝ :=
      (N : ℝ) ^ 2 * (k0 (1 / 2) / rate0 N (1 / 2) - k0 2 / rate0 N 2)
    let L_mix : ℝ := 128 / (96 + 9 * π ^ 2) - 32 / (120 + 9 * π ^ 2)
    let L_const : ℝ := 21 * π ^ 3 / 800
    let gateAt (z g : ℝ) : Prop :=
      0 ≤ g ∧ g ≤ 1 ∧ (z < 0 → g = 0) ∧ (0 < z → g = 1)
    let isSlidingPair (N : ℕ) (τ : ℝ) (xp xm gp gm : ℝ → ℝ → ℝ) : Prop :=
      let a : ℝ := rate0 N τ
      let v (t : ℝ) : ℝ := exp (-(a * t)) / (2 * (N : ℝ))
      (∀ z, xp z 0 = z) ∧ (∀ z, xm z 0 = z) ∧
      Measurable (Function.uncurry gp) ∧ Measurable (Function.uncurry gm) ∧
      (∀ t ≥ 0, ∀ z, gateAt (xp z t) (gp t z) ∧ gateAt (xm z t) (gm t z)) ∧
      (∀ z, (∀ s t, 0 ≤ s → s ≤ t → AbsolutelyContinuousOnInterval (xp z) s t) ∧
        (∀ s t, 0 ≤ s → s ≤ t → ∀ᵐ u ∂volume.restrict (Ioc s t),
          gateAt (xp z u) (gp u z) ∧
          HasDerivAt (xp z) ((1 - gp u z) * (-v u) + gp u z * v u) u)) ∧
      (∀ z, (∀ s t, 0 ≤ s → s ≤ t → AbsolutelyContinuousOnInterval (xm z) s t) ∧
        (∀ s t, 0 ≤ s → s ≤ t → ∀ᵐ u ∂volume.restrict (Ioc s t),
          gateAt (xm z u) (gm u z) ∧
          HasDerivAt (xm z) ((1 - gm u z) * v u + gm u z * (-v u)) u))
    -- (1) Distinct large-grid limits and certified numerical enclosures
    (∀ κ_mix κ_const : ℕ → ℝ,
      (∀ (N : ℕ), 3 ≤ N → Odd N →
        (∀ Z : (L : ℕ) → Bool → (Fin L → ℝ × (ℝ × ℝ)) → ℝ → (Fin (L + L) × Fin 3 → ℝ),
          (∀ L, isClarkeSelection L (fun i : Fin N => 1 + cos ((2 * π / (N : ℝ)) * (i : ℕ))) (Z L)) →
            Tendsto (fun L : ℕ => sqrt (2 * (L : ℝ)) * (popRefReLU N - slopeOf N (Z L)))
              atTop (𝓝 (κ_mix N))) ∧
        (∀ Z : (L : ℕ) → Bool → (Fin L → ℝ × (ℝ × ℝ)) → ℝ → (Fin (L + L) × Fin 3 → ℝ),
          (∀ L, isClarkeSelection L (fun _ : Fin N => (1 : ℝ)) (Z L)) →
            Tendsto (fun L : ℕ => sqrt (2 * (L : ℝ)) * (popRefReLU N - slopeOf N (Z L)))
              atTop (𝓝 (κ_const N)))) →
      Tendsto (fun N : ℕ => κ_mix N / (N : ℝ)) (atTop ⊓ 𝓟 {N | Odd N}) (𝓝 L_mix) ∧
      (0.53930430860 < L_mix ∧ L_mix < 0.53930430862) ∧
      Tendsto κ_const (atTop ⊓ 𝓟 {N | Odd N}) (𝓝 L_const) ∧
      Tendsto (fun N : ℕ => κ_const N / (N : ℝ)) (atTop ⊓ 𝓟 {N | Odd N}) (𝓝 0) ∧
      (0.81391476285786 < L_const ∧ L_const < 0.81391476285788)) ∧
    -- (2) Constant-target pure sliding: existence and a.e. vanishing D₁, strictly negative D₂
    (∀ (N : ℕ), 3 ≤ N → Odd N → ∀ q : Bool,
      let τ : ℝ := rate q
      let a : ℝ := rate0 N τ
      (∃ xp xm gp gm, isSlidingPair N τ xp xm gp gm) ∧
      ∀ xp xm gp gm, isSlidingPair N τ xp xm gp gm →
        ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
          (∫ z, (gp t z + gm t z - 2 * (if 0 < z then (1 : ℝ) else 0))) = 0 ∧
          (∫ z, (gp t z ^ 2 + gm t z ^ 2 - 2 * (if 0 < z then (1 : ℝ) else 0))) =
            -((1 - exp (-(a * t))) / (4 * (N : ℝ) * a)) ∧
          (∫ z, (gp t z ^ 2 + gm t z ^ 2 - 2 * (if 0 < z then (1 : ℝ) else 0))) < 0) := by
  sorry

end CircleFiniteWidth.Challenge
