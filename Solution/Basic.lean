import HeadlineSmooth
import HeadlineReLUComplete
import SmoothBiasTheorem
import SmoothCounterexampleLink
import FrozenEndpointMoment
import ReLUClarkeExperiment
import KappaConstLimit
import KappaPositive
import FiniteKappaMesh

/-!
# Formal Solution: Moving ReLU Gates Separate Finite-Width Layer-Rate Bias

This file proves the exact Mathlib-only theorem statements of `Challenge/Basic.lean`
from the kernel-verified `formal/` library with zero `sorry` and strictly Lean's three
standard axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace CircleFiniteWidth.Challenge

open scoped BigOperators NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

private theorem circleGrid_eq (N : ℕ) (i : Fin N) :
    MirrorParity.circleGrid N i =
      (cos ((2 * π / (N : ℝ)) * (i : ℕ)), sin ((2 * π / (N : ℝ)) * (i : ℕ))) := rfl

private theorem entries_integrable_of_growth {N : ℕ} {M : SmoothStaticAtom.Model} {D : ℝ≥0}
    (hD : M.growth D) (τ : ℝ) :
    Integrable (SmoothStaticAtom.entries N M τ) SmoothCoercivity.gaussianParam :=
  ((MirroredMoments.weight_integrable_pow 2).const_mul (SmoothStaticAtom.envelope D τ)).mono'
    (SmoothStaticAtom.measurable_entries N M τ).aestronglyMeasurable
    (ae_of_all _ fun p => SmoothStaticAtom.entries_bound hD τ p)

private theorem populationEntries_fst_eq {N : ℕ} {M : SmoothStaticAtom.Model} {D : ℝ≥0}
    (hD : M.growth D) (τ : ℝ) (i j : Fin N) :
    (SmoothPopulationSlope.populationEntries N M τ).1 i j =
      ∫ p, SmoothStaticAtom.raw M τ p (MirrorParity.circleGrid N i) (MirrorParity.circleGrid N j)
        ∂SmoothCoercivity.gaussianParam := by
  let r : (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.proj i
  let e : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact ((e.comp (r.comp (ContinuousLinearMap.fst ℝ _ _))).integral_comp_comm
    (entries_integrable_of_growth hD τ)).symm

private theorem populationEntries_snd_eq {N : ℕ} {M : SmoothStaticAtom.Model} {D : ℝ≥0}
    (hD : M.growth D) (τ : ℝ) (i : Fin N) :
    (SmoothPopulationSlope.populationEntries N M τ).2 i =
      ∫ p, (1 / (2 * π)) *
        (∫ a in Icc 0 (2 * π), SmoothStaticAtom.raw M τ p (MirrorParity.anglePoint a)
          (MirrorParity.circleGrid N i)) ∂SmoothCoercivity.gaussianParam := by
  let e : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact ((e.comp (ContinuousLinearMap.snd ℝ _ _)).integral_comp_comm
    (entries_integrable_of_growth hD τ)).symm

private theorem positiveGram_iff_quad {N : ℕ} (hN : 0 < N) {M : SmoothStaticAtom.Model} {D : ℝ≥0}
    (hD : M.growth D) :
    HeadlineSmooth.positiveGram N M ↔
      ∀ q : Bool, ∀ v : Fin N → ℝ, v ≠ 0 →
        0 < ∑ i : Fin N, ∑ j : Fin N,
          (∫ p, SmoothStaticAtom.raw M (SmoothBias.rate q) p
            (MirrorParity.circleGrid N i) (MirrorParity.circleGrid N j)
            ∂SmoothCoercivity.gaussianParam) * v i * v j := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hinner (q : Bool) (v : SmoothStaticAtom.Grid N) :
      inner ℝ v ((SmoothStaticAtom.populationAtom N M (SmoothBias.rate q)).1 v) =
        (∑ i : Fin N, ∑ j : Fin N,
          (∫ p, SmoothStaticAtom.raw M (SmoothBias.rate q) p
            (MirrorParity.circleGrid N i) (MirrorParity.circleGrid N j)
            ∂SmoothCoercivity.gaussianParam) * v i * v j) / (N : ℝ) := by
    rw [SmoothStaticAtom.population_assembly hD]
    let A : Matrix (Fin N) (Fin N) ℝ :=
      (SmoothPopulationSlope.populationEntries N M (SmoothBias.rate q)).1
    change inner ℝ v (CircleTangentDrift.gramOp A v) = _
    rw [PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, conj_trivial, CircleTangentDrift.gramOp_apply,
      div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change A i j * v j * v i = _
    dsimp only [A]
    rw [populationEntries_fst_eq hD]
    ring
  constructor
  · intro h q v hv
    let w : SmoothStaticAtom.Grid N := WithLp.toLp 2 v
    have hw : w ≠ 0 := by
      intro h0
      apply hv
      funext i
      exact congrFun (congrArg WithLp.ofLp h0) i
    have hpos := h q w hw
    rw [hinner q w] at hpos
    exact (div_pos_iff_of_pos_right hNpos).mp hpos
  · intro h q w hw
    rw [hinner q w]
    apply div_pos _ hNpos
    apply h q (fun i => w i)
    intro h0
    apply hw
    ext i
    exact congrFun h0 i

private theorem raw_frozen_eq (τ : ℝ) (p : MirrorParity.Param) (u v : MirrorParity.Plane) :
    SmoothStaticAtom.raw .frozen τ p u v =
      ((if 0 < MirrorParity.dot p.2 u then (1 : ℝ) else 0) * MirrorParity.dot p.2 u) *
      ((if 0 < MirrorParity.dot p.2 v then (1 : ℝ) else 0) * MirrorParity.dot p.2 v) +
      τ * p.1 ^ 2 *
        (if 0 < MirrorParity.dot p.2 u then (1 : ℝ) else 0) *
        (if 0 < MirrorParity.dot p.2 v then (1 : ℝ) else 0) * MirrorParity.dot u v := by
  simp only [SmoothStaticAtom.raw, SmoothStaticAtom.Model.site, MirrorParity.globalFrozen,
    MirrorParity.kernel, MirrorParity.frozen_slope]
  simp only [MirrorParity.val, MirrorParity.frozenSite]

private theorem mirrorInit_eq {L : ℕ} (z : Fin L → ℝ × (ℝ × ℝ)) :
    ReLUExperiment.initial z =
      fun p : Fin (L + L) × Fin 3 =>
        Fin.addCases
          (fun i => ![(z i).1, (z i).2.1, (z i).2.2] p.2)
          (fun i => ![-(z i).1, (z i).2.1, (z i).2.2] p.2) p.1 := by
  funext ⟨k, c⟩
  let ω := (SmoothReadout.sampleEquiv L).symm z
  have hatom (i : Fin L) : (ω (i, 0), ω (i, 1), ω (i, 2)) = z i := by
    rw [← SmoothReadout.sampleEquiv_apply]
    exact congrFun ((SmoothReadout.sampleEquiv L).apply_symm_apply z) i
  have h0 (i : Fin L) : ω (i, 0) = (z i).1 := congrArg Prod.fst (hatom i)
  have h1 (i : Fin L) : ω (i, 1) = (z i).2.1 := congrArg (fun q => q.2.1) (hatom i)
  have h2 (i : Fin L) : ω (i, 2) = (z i).2.2 := congrArg (fun q => q.2.2) (hatom i)
  change SmoothEnergy.mirror ω (k, c) = _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · fin_cases c <;> simp [SmoothEnergy.mirror, h0, h1, h2]
  · fin_cases c <;> simp [SmoothEnergy.mirror, h0, h1, h2]

private theorem rate0_explicit (N : ℕ) (τ : ℝ) :
    CircleFiniteMesh.rate0 N τ =
      (∑ i ∈ Finset.range N,
        (sin ((2 * π / (N : ℝ)) * (min i (N - i) : ℕ)) +
          (1 + τ) * (π - (2 * π / (N : ℝ)) * (min i (N - i) : ℕ)) *
            cos ((2 * π / (N : ℝ)) * (min i (N - i) : ℕ))) / (2 * π)) / (N : ℝ) := by
  unfold CircleFiniteMesh.rate0
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [CircleFiniteMesh.row_formula (Finset.mem_range.mp hi)]
  rfl

private theorem continuumPaired_explicit :
    CircleKappa.continuumPaired = 128 / (96 + 9 * π ^ 2) - 32 / (120 + 9 * π ^ 2) := by
  unfold CircleKappa.continuumPaired
  rw [CircleKappa.continuumCoeff_eq (by norm_num : (0 : ℝ) ≤ 2),
      CircleKappa.continuumCoeff_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  unfold CircleKappa.zeroRate CircleSpectrum.k0
  simp_rw [CircleKappa.firstRate_eq]
  field_simp [Real.pi_ne_zero]
  ring

/-- Proof of `Challenge.smooth_and_frozen_inverse_width_law` (Theorem 1). -/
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
  intro ν μ dot grid rate kick reflect fieldOf residualOf isPhysical readoutOf observedOf
    contrastOf interpolatesOf atomKernel popRef posGram smoothAct smoothSlope frozenAct frozenSlope
  -- Helper equivalences between Mathlib-only predicates and `SmoothBias.Physical`
  have phys_smooth {N L : ℕ} (σ : ℝ → ℝ) (hσ : ContDiff ℝ 3 σ) (y : Fin N → ℝ)
      (P Q : SmoothBias.Branch L) :
      isPhysical L (smoothAct σ) (smoothSlope σ) y P Q ↔
        SmoothBias.Physical (.smooth σ hσ) y P Q := by
    constructor
    · rintro ⟨hp, hm1, hm2⟩
      exact ⟨fun q z => ⟨(hp q z).1, (hp q z).2.1, (hp q z).2.2.1, (hp q z).2.2.2⟩, hm1, hm2⟩
    · intro h
      exact ⟨fun q z => ⟨(h.paths q z).positive_init, (h.paths q z).negative_init,
        (h.paths q z).positive_ode, (h.paths q z).negative_ode⟩, h.pos_meas, h.neg_meas⟩
  have phys_frozen {N L : ℕ} (y : Fin N → ℝ) (P Q : SmoothBias.Branch L) :
      isPhysical L frozenAct frozenSlope y P Q ↔ SmoothBias.Physical .frozen y P Q := by
    have hfield (τ : ℝ) (r : Fin N → ℝ) (z₀ p : MirrorParity.Param) :
        fieldOf frozenAct frozenSlope τ r z₀ p =
          MirrorParity.field τ r (fun i => SmoothStaticAtom.Model.frozen.site z₀ (MirrorParity.circleGrid N i)) p := by
      simp only [fieldOf, MirrorParity.field, SmoothStaticAtom.Model.site, MirrorParity.globalFrozen,
        MirrorParity.frozen_slope]
      simp only [MirrorParity.val, MirrorParity.frozenSite, frozenAct, frozenSlope, dot, grid, circleGrid_eq]
      rfl
    constructor
    · rintro ⟨hp, hm1, hm2⟩
      refine ⟨fun q z => ⟨(hp q z).1, (hp q z).2.1, ?_, ?_⟩, hm1, hm2⟩
      · intro j t ht
        convert (hp q z).2.2.1 j t ht using 1
        exact congrArg (kick L • ·) (hfield _ _ _ _).symm
      · intro j t ht
        convert (hp q z).2.2.2 j t ht using 1
        exact congrArg (kick L • ·) (hfield _ _ _ _).symm
    · intro h
      refine ⟨fun q z => ⟨(h.paths q z).positive_init, (h.paths q z).negative_init, ?_, ?_⟩,
        h.pos_meas, h.neg_meas⟩
      · intro j t ht
        convert (h.paths q z).positive_ode j t ht using 1
        exact congrArg (kick L • ·) (hfield _ _ _ _)
      · intro j t ht
        convert (h.paths q z).negative_ode j t ht using 1
        exact congrArg (kick L • ·) (hfield _ _ _ _)
  have popRef_smooth (N : ℕ) [NeZero N] (hN : 0 < N) (σ : ℝ → ℝ) (hσ : ContDiff ℝ 3 σ)
      {D : ℝ≥0} (hg : (SmoothStaticAtom.Model.smooth σ hσ).growth D) (t : Option ℝ) :
      popRef N hN (smoothAct σ) (smoothSlope σ) t =
        HeadlineSmooth.populationReference N (.smooth σ hσ) t := by
    have h0 : (⟨0, hN⟩ : Fin N) = 0 := rfl
    unfold HeadlineSmooth.populationReference SmoothBias.paired
    simp only [popRef, h0, SmoothPopulationSlope.populationSlope, SmoothPopulationSlope.constantRate,
      SmoothPopulationSlope.constantRow, populationEntries_fst_eq hg, populationEntries_snd_eq hg,
      SmoothBias.rate]
    rfl
  have popRef_frozen (N : ℕ) [NeZero N] (hN : 0 < N) (t : Option ℝ) :
      popRef N hN frozenAct frozenSlope t =
        HeadlineSmooth.populationReference N .frozen t := by
    have h0 : (⟨0, hN⟩ : Fin N) = 0 := rfl
    have hraw (τ : ℝ) (p : MirrorParity.Param) (u v : MirrorParity.Plane) :
        atomKernel frozenAct frozenSlope τ p u v = SmoothStaticAtom.raw .frozen τ p u v :=
      (raw_frozen_eq τ p u v).symm
    unfold HeadlineSmooth.populationReference SmoothBias.paired
    simp only [popRef, h0, SmoothPopulationSlope.populationSlope, SmoothPopulationSlope.constantRate,
      SmoothPopulationSlope.constantRow, populationEntries_fst_eq SmoothStaticAtom.frozen_growth,
      populationEntries_snd_eq SmoothStaticAtom.frozen_growth, SmoothBias.rate, hraw]
    rfl
  have hcard (N : ℕ) : (2 : ℝ) * (Fintype.card (SmoothCoercivity.Entry N) : ℝ) = 4 * (N : ℝ) ^ 2 := by
    simp only [SmoothCoercivity.Entry, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Smooth C³ laws
    intro N hN hodd σ hσ ⟨D, hD1, h0, h1, h2, h3⟩ hgram y hy
    have : NeZero N := ⟨by omega⟩
    have hN0 : 0 < N := by omega
    let d : ℝ≥0 := ⟨D, zero_le_one.trans hD1⟩
    have hgrowth : (SmoothStaticAtom.Model.smooth σ hσ).growth d :=
      SmoothStaticAtom.smooth_growth σ hσ d h0 (fun u => h1 u)
    have hjets : SmoothGoodDynamics.jets (.smooth σ hσ) d :=
      SmoothGoodDynamics.smooth_jets hσ h0 h1 h2 h3
    have hposGram : HeadlineSmooth.positiveGram N (.smooth σ hσ) :=
      (positiveGram_iff_quad hN0 hgrowth).mpr hgram
    obtain ⟨lam, hlam, hgap⟩ := HeadlineSmooth.gap_of_positiveGram hposGram
    refine ⟨?_, ?_, ?_⟩
    · intro L
      exact ⟨HeadlineSmooth.positive (.smooth σ hσ) y, HeadlineSmooth.negative (.smooth σ hσ) y,
        (phys_smooth σ hσ y _ _).mpr (HeadlineSmooth.physical (.smooth σ hσ) y)⟩
    · obtain ⟨c, C, hc, hC, hwin⟩ :=
        SmoothBiasTheorem.finite_window_all hN0 d hD1 hjets lam hlam hgap y
      refine ⟨c, C, hc, hC, fun L hL P Q hPQ T hT hTexp => ?_⟩
      have hphys := (phys_smooth σ hσ y P Q).mp hPQ
      have hbound := hwin L hL P Q hphys T hT hTexp
      rw [SmoothBias.shortfall, HeadlineSmooth.reference_eq hgrowth hlam hgap y hy,
        ← popRef_smooth N hN0 σ hσ hgrowth] at hbound
      exact hbound
    · obtain ⟨b, C, hb, hC, hcond⟩ :=
        SmoothBiasTheorem.conditional_endpoint hN0 d hD1 hjets lam hlam hgap y
      refine ⟨b, C, hb, hC, ?_⟩
      filter_upwards [hcond] with L hL
      obtain ⟨G, hGmeas, hGrare, hGmass, ⟨R, htrains⟩, hobs⟩ := hL
      refine ⟨G, hGmeas, ?_, hGmass, fun P Q hPQ => ?_⟩
      · rwa [hcard N] at hGrare
      · have hphys := (phys_smooth σ hσ y P Q).mp hPQ
        obtain ⟨hlim, herr⟩ := hobs P Q hphys
        refine ⟨fun z hz q => ⟨?_, hlim z hz q⟩, ?_⟩
        · exact (SmoothGoodDynamics.interpolate_on_trainsOn hD1 hjets
            (hphys.paths q z) (htrains z hz)).2
        · rw [SmoothBias.conditionalShortfall,
            HeadlineSmooth.reference_eq hgrowth hlam hgap y hy,
            ← popRef_smooth N hN0 σ hσ hgrowth] at herr
          exact herr
  · -- Part (2): Globally frozen ReLU laws
    intro N hN hodd y hy
    have : NeZero N := ⟨by omega⟩
    have hN0 : 0 < N := by omega
    obtain ⟨lam, hlam, hgap⟩ := SmoothBias.frozen_population_gap hN hodd
    have hjets : SmoothGoodDynamics.jets .frozen (1 : ℝ≥0) :=
      SmoothGoodDynamics.frozen_jets le_rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro L
      exact ⟨HeadlineSmooth.positive .frozen y, HeadlineSmooth.negative .frozen y,
        (phys_frozen y _ _).mpr (HeadlineSmooth.physical .frozen y)⟩
    · intro L hL P Q hPQ q z
      have hphys := (phys_frozen y P Q).mp hPQ
      exact ((FrozenEndpointMoment.single_endpoint hN0 y q).choose_spec.2 L hL P Q hphys z).1
    · obtain ⟨c, C, hc, hC, hwin⟩ :=
        SmoothBiasTheorem.finite_window_all hN0 1 le_rfl hjets lam hlam hgap y
      refine ⟨c, C, hc, hC, fun L hL P Q hPQ T hT hTexp => ?_⟩
      have hphys := (phys_frozen y P Q).mp hPQ
      have hbound := hwin L hL P Q hphys T hT hTexp
      rw [SmoothBias.shortfall,
        HeadlineSmooth.reference_eq SmoothStaticAtom.frozen_growth hlam hgap y hy,
        ← popRef_frozen N hN0] at hbound
      exact hbound
    · obtain ⟨b, C, hb, hC, hcond⟩ :=
        SmoothBiasTheorem.conditional_endpoint hN0 1 le_rfl hjets lam hlam hgap y
      refine ⟨b, C, hb, hC, ?_⟩
      filter_upwards [hcond] with L hL
      obtain ⟨G, hGmeas, hGrare, hGmass, ⟨R, htrains⟩, hobs⟩ := hL
      refine ⟨G, hGmeas, ?_, hGmass, fun P Q hPQ => ?_⟩
      · rwa [hcard N] at hGrare
      · have hphys := (phys_frozen y P Q).mp hPQ
        obtain ⟨hlim, herr⟩ := hobs P Q hphys
        refine ⟨fun z hz q => ⟨?_, hlim z hz q⟩, ?_⟩
        · exact (SmoothGoodDynamics.interpolate_on_trainsOn le_rfl hjets
            (hphys.paths q z) (htrains z hz)).2
        · rw [SmoothBias.conditionalShortfall,
            HeadlineSmooth.reference_eq SmoothStaticAtom.frozen_growth hlam hgap y hy,
            ← popRef_frozen N hN0] at herr
          exact herr
    · obtain ⟨C, hC, huncond⟩ := SmoothBiasTheorem.frozen_endpoint_all hN hodd y
      refine ⟨C, hC, fun L hL P Q hPQ => ?_⟩
      have hphys := (phys_frozen y P Q).mp hPQ
      have hbound := huncond L hL P Q hphys
      rw [SmoothBias.shortfall,
        HeadlineSmooth.reference_eq SmoothStaticAtom.frozen_growth hlam hgap y hy,
        ← popRef_frozen N hN0] at hbound
      exact hbound
  · -- Part (3): Sharpness C^∞ counterexample on N = 3
    obtain ⟨hcinf, hallD, hmean, hpos, _, _, _⟩ := HeadlineSmooth.sharpness
    obtain ⟨D, hD1, h0, h1, _, _⟩ := SmoothCounterexampleLink.derivative_witness
    let d : ℝ≥0 := ⟨D, zero_le_one.trans hD1⟩
    have hgrowth : SmoothCounterexampleLink.model.growth d :=
      SmoothStaticAtom.smooth_growth ActivationBands.sigma ActivationBands.sigma_smooth d h0
        (fun u => h1 u)
    refine ⟨ActivationBands.sigma, CounterModel.target, hcinf, hallD, hmean,
      (positiveGram_iff_quad (by decide) hgrowth).mp hpos, fun b hb => ?_⟩
    refine ⟨SmoothCounterexampleLink.rare b, SmoothCounterexampleLink.measurable_rare b,
      fun P Q hPQ => ?_⟩
    have hphys := (phys_smooth ActivationBands.sigma ActivationBands.sigma_smooth
      CounterModel.target P Q).mp hPQ
    refine ⟨fun z hz q => ⟨SmoothCounterexampleLink.on_boxes_interpolate hb hphys hz q, ?_⟩,
      SmoothCounterexampleLink.restricted_contrast_top hb hphys,
      SmoothCounterexampleLink.contrast_not_integrable hb hphys⟩
    obtain ⟨v, hv⟩ := SmoothCounterexampleLink.on_boxes_converge hb hphys hz q
    have hlim : Tendsto (SmoothGoodDynamics.readout SmoothCounterexampleLink.model z (P q z) (Q q z))
        atTop (𝓝 (limUnder atTop (SmoothGoodDynamics.readout SmoothCounterexampleLink.model z (P q z) (Q q z)))) := by
      rwa [hv.limUnder_eq]
    exact hlim

/-- Proof of `Challenge.moving_relu_sqrt_width_separation` (Theorem 2). -/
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
  intro ν μ grid rate mirrorInit pre netOut empLoss negGrad clarkeHull isClarkeSelection
    liveReadout endpointOf contrastOf slopeOf distN rate0 k0 popRefReLU singleConst kappaConst
  have sel_iff {N L : ℕ} (y : Fin N → ℝ) (Z : ReLUExperiment.Trajectories L) :
      isClarkeSelection L y Z ↔ ReLUClarkeExperiment.Selection y Z := by
    have hinit (z : Fin L → ℝ × (ℝ × ℝ)) : mirrorInit z = ReLUExperiment.initial z :=
      (mirrorInit_eq z).symm
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨fun q z => (h1 q z).trans (hinit z), h2, h3, h4⟩
    · intro h
      exact ⟨fun q z => (h.start q z).trans (hinit z).symm, h.measurable_state, h.ac, h.inclusion⟩
  have hslope {L : ℕ} (N : ℕ) (Z : ReLUExperiment.Trajectories L) :
      slopeOf N Z = ReLUExperiment.slope N Z := rfl
  have hpop (N : ℕ) [NeZero N] : popRefReLU N = HeadlineReLU.populationReference N := by
    rw [HeadlineReLU.populationReference_eq]
    simp only [popRefReLU, rate0, distN, k0, CircleSpectrum.k0, ← rate0_explicit]
  have hkappaConst (N : ℕ) : kappaConst N = HeadlineReLU.kappaMirConst N := by
    simp only [kappaConst, singleConst, rate0, distN, k0, HeadlineReLU.kappaMirConst,
      CircleConstKappa.paired, CircleConstKappa.single, CircleKink.constantCoeff,
      CircleSpectrum.k0, ← rate0_explicit]
  constructor
  · intro N L y
    constructor
    · obtain ⟨Z, hZ⟩ := ReLUClarkeExperiment.exists_selection (L := L) y
      exact ⟨Z, (sel_iff y Z).mpr hZ⟩
    · intro hN hL Z hZ
      have hsel := (sel_iff y Z).mp hZ
      exact ⟨fun q => ReLUClarkeExperiment.every_seed_endpoint hN hL hsel q,
        ReLUClarkeExperiment.integrable_contrast hN hL hsel⟩
  · intro N hN hodd
    let _ : NeZero N := ⟨by omega⟩
    have hlaw := HeadlineReLU.coupled_law
    obtain ⟨hposMix, hposConst⟩ := hlaw.positive N hN hodd
    refine ⟨HeadlineReLU.kappaMirMixed N, hposMix, (hkappaConst N).symm ▸ hposConst, ?_, ?_⟩
    · intro Z hZ
      have hsel : ∀ L, ReLUClarkeExperiment.Selection
          (fun i : Fin N => 1 + cos (CircleFiniteMesh.angle N i)) (Z L) :=
        fun L => (sel_iff _ (Z L)).mp (hZ L)
      refine ⟨?_, ?_⟩
      · simpa only [hpop N, hslope] using hlaw.mixed N hN hodd Z hsel
      · have hsep := HeadlineReLU.separation (N := N) hN hodd true Z
          (by simpa only [funext (HeadlineReLU.labels_mixed N)] using hsel)
        simpa only [hpop N, hslope] using hsep
    · intro Z hZ
      have hsel : ∀ L, ReLUClarkeExperiment.Selection (fun _ : Fin N => (1 : ℝ)) (Z L) :=
        fun L => (sel_iff _ (Z L)).mp (hZ L)
      refine ⟨?_, ?_⟩
      · simpa only [hpop N, hslope, hkappaConst N] using hlaw.constant N hN hodd Z hsel
      · have hsep := HeadlineReLU.separation (N := N) hN hodd false Z
          (by simpa only [funext (HeadlineReLU.labels_constant N)] using hsel)
        simpa only [hpop N, hslope] using hsep

/-- Proof of `Challenge.large_grid_limits_and_pure_sliding` (Theorem 3). -/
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
  intro ν μ grid rate mirrorInit pre netOut empLoss negGrad clarkeHull isClarkeSelection
    liveReadout slopeOf distN rate0 k0 popRefReLU L_mix L_const gateAt isSlidingPair
  have sel_iff {N L : ℕ} (y : Fin N → ℝ) (Z : ReLUExperiment.Trajectories L) :
      isClarkeSelection L y Z ↔ ReLUClarkeExperiment.Selection y Z := by
    have hinit (z : Fin L → ℝ × (ℝ × ℝ)) : mirrorInit z = ReLUExperiment.initial z :=
      (mirrorInit_eq z).symm
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨fun q z => (h1 q z).trans (hinit z), h2, h3, h4⟩
    · intro h
      exact ⟨fun q z => (h.start q z).trans (hinit z).symm, h.measurable_state, h.ac, h.inclusion⟩
  have hslope {L : ℕ} (N : ℕ) (Z : ReLUExperiment.Trajectories L) :
      slopeOf N Z = ReLUExperiment.slope N Z := rfl
  have hpop (N : ℕ) [NeZero N] : popRefReLU N = HeadlineReLU.populationReference N := by
    rw [HeadlineReLU.populationReference_eq]
    simp only [popRefReLU, rate0, distN, k0, CircleSpectrum.k0, ← rate0_explicit]
  constructor
  · intro κ_mix κ_const hrealize
    have hlaw := HeadlineReLU.coupled_law
    have hmix_eq : ∀ N : ℕ, 3 ≤ N → Odd N → κ_mix N = HeadlineReLU.kappaMirMixed N := by
      intro N hN hodd
      let _ : NeZero N := ⟨by omega⟩
      choose Z hZ using fun L : ℕ =>
        ReLUClarkeExperiment.exists_selection (L := L)
          (fun i : Fin N => 1 + cos (CircleFiniteMesh.angle N i))
      have h1 := (hrealize N hN hodd).1 Z (fun L => (sel_iff _ (Z L)).mpr (hZ L))
      have h2 := hlaw.mixed N hN hodd Z hZ
      simp_rw [hpop N, hslope] at h1
      exact tendsto_nhds_unique h1 h2
    have hconst_eq : ∀ N : ℕ, 3 ≤ N → Odd N → κ_const N = HeadlineReLU.kappaMirConst N := by
      intro N hN hodd
      let _ : NeZero N := ⟨by omega⟩
      choose Z hZ using fun L : ℕ =>
        ReLUClarkeExperiment.exists_selection (L := L) (fun _ : Fin N => (1 : ℝ))
      have h1 := (hrealize N hN hodd).2 Z (fun L => (sel_iff _ (Z L)).mpr (hZ L))
      have h2 := hlaw.constant N hN hodd Z hZ
      simp_rw [hpop N, hslope] at h1
      exact tendsto_nhds_unique h1 h2
    have hev : ∀ᶠ N : ℕ in atTop ⊓ 𝓟 {N | Odd N}, 3 ≤ N ∧ Odd N := by
      rw [eventually_inf_principal]
      filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN hodd
      exact ⟨hN, hodd⟩
    refine ⟨?_, ?_, ?_, ?_, hlaw.constant_enclosure⟩
    · dsimp only [L_mix]
      rw [← continuumPaired_explicit]
      exact hlaw.mixed_ratio.congr'
        (hev.mono fun N ⟨hN, hodd⟩ => by dsimp only; rw [hmix_eq N hN hodd])
    · dsimp only [L_mix]
      rw [← continuumPaired_explicit]
      exact hlaw.enclosure
    · exact (hlaw.constant_limit.mono_left inf_le_left).congr'
        (hev.mono fun N ⟨hN, hodd⟩ => (hconst_eq N hN hodd).symm)
    · exact (hlaw.constant_ratio.mono_left inf_le_left).congr'
        (hev.mono fun N ⟨hN, hodd⟩ => by dsimp only; rw [hconst_eq N hN hodd])
  · intro N hN hodd q
    let τ : ℝ := rate q
    have hτ0 : 0 ≤ τ := by cases q <;> norm_num [τ, rate]
    have hτ2 : τ ≤ 2 := by cases q <;> norm_num [τ, rate]
    have hrate_eq : rate0 N τ = CircleFiniteMesh.rate0 N τ := (rate0_explicit N τ).symm
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have ha_pos : 0 < CircleFiniteMesh.rate0 N τ := CircleConstKappa.rate_pos hN hodd hτ0 hτ2
    have hlv (u : ℝ) :
        CircleKappaLargeGrid.leftV N (CircleFiniteMesh.rate0 N τ) (CircleFiniteMesh.rate1 N τ) 0 0 u =
          -(exp (-(rate0 N τ * u)) / (2 * (N : ℝ))) := by
      rw [← hrate_eq]
      simp [CircleKappaLargeGrid.leftV, CircleKappaLargeGrid.selfVelocity, CircleKappa.decay]
      ring
    have hrv (u : ℝ) :
        CircleKappaLargeGrid.rightV N (CircleFiniteMesh.rate0 N τ) (CircleFiniteMesh.rate1 N τ) 0 0 u =
          exp (-(rate0 N τ * u)) / (2 * (N : ℝ)) := by
      rw [← hrate_eq]
      simp [CircleKappaLargeGrid.rightV, CircleKappaLargeGrid.selfVelocity, CircleKappa.decay]
      ring
    constructor
    · obtain ⟨f⟩ := CircleConstKappa.paths_exist hNpos ha_pos (CircleFiniteMesh.rate1 N τ)
      refine ⟨f.xp, f.xm, f.gp, f.gm, f.xp0, f.xm0, f.gp_meas, f.gm_meas,
        fun t ht z => ⟨f.gp_gate t ht z, f.gm_gate t ht z⟩,
        fun z => ⟨(f.pos z).ac, fun s t hs hst => ?_⟩,
        fun z => ⟨(f.neg z).ac, fun s t hs hst => ?_⟩⟩
      · filter_upwards [(f.pos z).ode s t hs hst] with u hu
        refine ⟨hu.1, ?_⟩
        have hd := hu.2
        simp only [CircleKink.normalVelocity, hlv, hrv] at hd
        exact hd
      · filter_upwards [(f.neg z).ode s t hs hst] with u hu
        refine ⟨hu.1, ?_⟩
        have hd := hu.2
        simp only [CircleKink.normalVelocity, hlv, hrv, neg_neg] at hd
        exact hd
    · intro xp xm gp gm ⟨hxp0, hxm0, hgpM, hgmM, hgate, hpos, hneg⟩
      let f : CircleKappaLargeGrid.PathFamily N (CircleFiniteMesh.rate0 N τ)
          (CircleFiniteMesh.rate1 N τ) 0 0 :=
        { xp := xp
          xm := xm
          gp := gp
          gm := gm
          xp0 := hxp0
          xm0 := hxm0
          gp_meas := hgpM
          gm_meas := hgmM
          gp_gate := fun t ht z => (hgate t ht z).1
          gm_gate := fun t ht z => (hgate t ht z).2
          pos := fun z => ⟨(hpos z).1, fun s t hs hst => by
            filter_upwards [(hpos z).2 s t hs hst] with u hu
            refine ⟨hu.1, ?_⟩
            have hd := hu.2
            simp only [CircleKink.normalVelocity, hlv, hrv]
            exact hd⟩
          neg := fun z => ⟨(hneg z).1, fun s t hs hst => by
            filter_upwards [(hneg z).2 s t hs hst] with u hu
            refine ⟨hu.1, ?_⟩
            have hd := hu.2
            simp only [CircleKink.normalVelocity, hlv, hrv, neg_neg]
            exact hd⟩ }
      filter_upwards [CircleConstKappa.path_defects hNpos ha_pos f] with t ht
      refine ⟨?_, ?_, ?_⟩
      · simpa only [CircleKappaGate.D, CircleKappaGate.traceDensity, CircleKappaGate.initGate,
          pow_one] using ht.1
      · have h2 := ht.2.1
        simp only [CircleKappaGate.D, CircleKappaGate.traceDensity, CircleKappaGate.initGate,
          CircleKink.constantClock, ← hrate_eq] at h2
        rw [h2]
        ring
      · simpa only [CircleKappaGate.D, CircleKappaGate.traceDensity, CircleKappaGate.initGate]
          using ht.2.2

end CircleFiniteWidth.Challenge
