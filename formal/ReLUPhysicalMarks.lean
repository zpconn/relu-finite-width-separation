module
public import ReLUMarkedConvergence
public import ReLUExperiment
import all ReLUMarkedConvergence
import all ReLUTubeMeasure
import all SmoothStaticTaylor
import all SmoothCoercivity
import Mathlib.Tactic

/-! Normal-coordinate marks directly on the original Cartesian Gaussian samples.
The finite-width statistic uses one mark per independent pair. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real CircleSmoothStatic
open scoped Topology
namespace CircleFiniteWidth.ReLUTubeMeasure

abbrev Marks := (ℝ × ℝ) × ℝ
abbrev markLaw := normal.prod normal
abbrev limitingMarks := markLaw.prod (volume : Measure ℝ)

def chartSamples (θ : ℝ) (L : ℕ) : ReLUExperiment.Sample L ≃ᵐ (Fin L → Marks) :=
  MeasurableEquiv.piCongrRight fun _ => faceChart θ

theorem chartSamples_law (θ : ℝ) (L : ℕ) : MeasurePreserving (chartSamples θ L)
    (ReLUExperiment.law L) (draws (markLaw.prod normal) L) :=
  measurePreserving_pi _ _ (fun _ : Fin L => faceChart_law θ)

def mark {L : ℕ} (θ : ℝ) (z : ReLUExperiment.Sample L) (j : Fin L) :=
  shrink (physicalScale L) (faceChart θ (z j))

def statistic (θ : ℝ) (F : Marks → ℝ) {L : ℕ} (z : ReLUExperiment.Sample L) :=
  ((L:ℝ)*physicalScale L)⁻¹ * ∑ j, F (mark θ z j)

theorem statistic_eq (θ : ℝ) (F : Marks → ℝ) {L : ℕ} (z : ReLUExperiment.Sample L) :
    statistic θ F z = empirical (stripTest (physicalScale L) F) (chartSamples θ L z) := by
  change ((L:ℝ)*physicalScale L)⁻¹ * ∑ j, F (mark θ z j) =
    (L:ℝ)⁻¹ * ∑ j, (F (mark θ z j)/(physicalScale L))
  rw [←Finset.sum_div,div_eq_mul_inv,mul_inv_rev]
  ring

theorem physical_mark_limit (θ : ℝ) (F : Marks → ℝ) (mf : Measurable F)
    (K : ℝ) (bk : ∀ p, |F p| ≤ K) (fi : Integrable F limitingMarks)
    (f2 : Integrable (fun p => F p ^2) limitingMarks) :
    let a := density 0 * ∫ p, F p ∂limitingMarks
    Tendsto (fun L : ℕ => ∫ z, |statistic θ F z-a| ∂ReLUExperiment.law L) atTop (𝓝 0) := by
  have h := empirical_strip_limit markLaw F mf K bk fi f2 physicalScale
    scale_limits.1 scale_limits.2.1 scale_limits.2.2
  apply h.congr
  intro L
  simp_rw [statistic_eq]
  exact ((chartSamples_law θ L).integral_comp' _).symm

theorem statistic_L2 (θ : ℝ) (L : ℕ) (F : Marks → ℝ) (mf : Measurable F)
    (K : ℝ) (bk : ∀ p, |F p| ≤ K) : MemLp (fun z : ReLUExperiment.Sample L => statistic θ F z) 2
      (ReLUExperiment.law L) := by
  simp_rw [statistic_eq]
  exact (empirical_L2 (markLaw.prod normal) (strip_L2 markLaw F mf K bk (physicalScale L))).comp_measurePreserving (chartSamples_law θ L)

theorem statistic_mean (θ : ℝ) (L : ℕ) (hL : 0<L) (F : Marks → ℝ) (mf : Measurable F)
    (K : ℝ) (bk : ∀ p, |F p|≤K) (fi : Integrable F limitingMarks) :
    (∫ z : ReLUExperiment.Sample L, statistic θ F z ∂ReLUExperiment.law L)
      = ∫ p, density (physicalScale L*p.2)*F p ∂limitingMarks := by
  simp_rw [statistic_eq]
  rw [(chartSamples_law θ L).integral_comp' (empirical (stripTest (physicalScale L) F)),
    empirical_mean _ hL ((strip_L2 markLaw F mf K bk (physicalScale L)).integrable (by norm_num))]
  have h : 0<physicalScale L := by dsimp [physicalScale]; positivity
  change (∫ p, F (shrink (physicalScale L) p)/physicalScale L ∂markLaw.prod normal) = _
  rw [integral_div,marked_rescale markLaw F mf K bk fi h,mul_div_cancel_left₀ _ h.ne']

/-- On average, even a seed-dependent exceptional set of network states
carries asymptotically zero marked mass. This requires no independence of
the exceptional event and the marked pairs. -/
theorem discarded_marks (θ : ℝ) (F : Marks → ℝ) (mf : Measurable F)
    (K : ℝ) (bk : ∀ p, |F p|≤K) (fi : Integrable F limitingMarks)
    (f2 : Integrable (fun p => F p ^2) limitingMarks)
    (B : (L : ℕ) → Set (ReLUExperiment.Sample L))
    (rare : Tendsto (fun L => (ReLUExperiment.law L).real (B L)) atTop (𝓝 0)) :
    Tendsto (fun L : ℕ => ∫ z in B L, |statistic θ F z| ∂ReLUExperiment.law L) atTop (𝓝 0) := by
  let a := density 0 * ∫ p, F p ∂limitingMarks
  have h := (physical_mark_limit θ F mf K bk fi f2).add (rare.mul_const |a|)
  rw [zero_mul,add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) (Eventually.of_forall ?_)
  intro L
  let X := fun z : ReLUExperiment.Sample L => statistic θ F z
  let μ := ReLUExperiment.law L
  have hi : Integrable X μ := (statistic_L2 θ L F mf K bk).integrable (by norm_num)
  have hdiff : Integrable (fun z => |X z-a|) μ := (hi.sub (integrable_const a)).abs
  have dom := integral_mono (μ:=μ.restrict (B L)) hi.abs.integrableOn
    (hdiff.integrableOn.add (integrable_const |a|)) (fun z => by
      change |X z|≤|X z-a|+|a|
      simpa using abs_sub_le (X z) a 0)
  refine dom.trans ?_
  change (∫ z in B L, |X z-a|+|a| ∂μ) ≤ _
  rw [integral_add hdiff.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul]
  exact add_le_add_left (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun _ => abs_nonneg _) hdiff) _

end CircleFiniteWidth.ReLUTubeMeasure
