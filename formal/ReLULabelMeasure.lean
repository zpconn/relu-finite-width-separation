module
public import ReLUPhysicalMarks
import all ReLUTubeMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Almost-everywhere transport of the microscopic label to the physical face chart. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
namespace CircleFiniteWidth.ReLULabelMeasure
open ReLUTubeMeasure

/-- A full-Lebesgue-measure property in each orientation holds for the rescaled physical
normal mark. No joint measurability of the original predicate is needed. -/
theorem ae_label {τ : ℝ} (hτ : 0 < τ) {H : Bool → ℝ → Prop}
    (h : ∀ d, ∀ᵐ u : ℝ, H d u) :
    ∀ᵐ p : Marks ∂limitingMarks, p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 ∧
      H (decide (0 < p.1.2)) (p.2 / (τ * |p.1.1|)) := by
  have := nullSingletonClass_gaussianReal (μ:=0) (by norm_num : (1:NNReal) ≠ 0)
  have h0 : ∀ᵐ a ∂normal, a ≠ 0 := by rw [ae_iff]; simp
  have ha : ∀ᵐ p ∂markLaw, p.1 ≠ 0 :=
    measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually h0
  have ht : ∀ᵐ p ∂markLaw, p.2 ≠ 0 :=
    measurePreserving_snd.quasiMeasurePreserving.tendsto_ae.eventually h0
  obtain ⟨S, hS, mS, sub⟩ := ((h false).and (h true)).exists_measurable_mem
  have hm : Measurable (fun p : Marks => p.2 / (τ * |p.1.1|)) := by fun_prop
  have hp : ∀ᵐ p : Marks ∂limitingMarks, p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 ∧
      p.2 / (τ * |p.1.1|) ∈ S := by
    apply (Measure.ae_prod_iff_ae_ae _).2
    · filter_upwards [ha, ht] with v hv hw
      have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
        (inv_ne_zero (mul_ne_zero hτ.ne' (abs_ne_zero.mpr hv)))
      have hpre := hq.tendsto_ae.eventually (show ∀ᵐ u : ℝ, u ∈ S from hS)
      filter_upwards [hpre] with u hu
      exact ⟨hv, hw, by simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hu⟩
    · exact (((measurableSet_singleton (0:ℝ)).preimage
        (measurable_fst.comp measurable_fst)).compl).inter
        ((((measurableSet_singleton (0:ℝ)).preimage
        (measurable_snd.comp measurable_fst)).compl).inter (mS.preimage hm))
  filter_upwards [hp] with p hp
  refine ⟨hp.1, hp.2.1, ?_⟩
  have hal := sub _ hp.2.2
  cases decide (0 < p.1.2)
  · exact hal.1
  · exact hal.2

end CircleFiniteWidth.ReLULabelMeasure
