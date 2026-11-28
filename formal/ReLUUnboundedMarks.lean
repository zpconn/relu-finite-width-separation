module
public import ReLUAdaptiveMarks
public import ReLUCutoff
import all ReLUCutoff
import all ReLUPhysicalMarks
import all ReLUMarkedConvergence
import all ReLUTubeMeasure
import all SmoothStaticTaylor
import Mathlib.Tactic

/-! Width-uniform control of unbounded Gaussian strip marks directly from
their integral against Gaussian readout and tangent times Lebesgue normal. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set ProbabilityTheory CircleSmoothStatic
open scoped Topology
namespace CircleFiniteWidth.ReLUFluxTransfer
open ReLUTubeMeasure

theorem scaled_integrable {B : Marks → ℝ} (mb : Measurable B) (bi : Integrable B limitingMarks)
    {e : ℝ} (he : 0<e) : Integrable (fun p => B (shrink e p)) limitingMarks := by
  have ms : Measurable (shrink (Ω:=ℝ × ℝ) e) := measurable_fst.prodMk (measurable_snd.div_const _)
  obtain ⟨slices,outer⟩ := (integrable_prod_iff bi.aestronglyMeasurable).1 bi
  apply (integrable_prod_iff (mb.comp ms).aestronglyMeasurable).2
  refine ⟨slices.mono fun x h => (integrable_comp_div_iff _ he.ne').2 h,?_⟩
  have I (x : ℝ × ℝ) : (∫ z, ‖B (shrink e (x,z))‖)= e*(∫ z, ‖B (x,z)‖) := by
    exact (Measure.integral_comp_div (fun z => ‖B (x,z)‖) e).trans (by rw [abs_of_pos he,smul_eq_mul])
  change Integrable (fun x : ℝ × ℝ => ∫ z, ‖B (shrink e (x,z))‖) markLaw
  simp_rw [I]
  exact outer.const_mul e

theorem weighted_mean {B : Marks → ℝ} (mb : Measurable B) (bi : Integrable B limitingMarks)
    {e : ℝ} (he : 0<e) :
    (∫ p, B (shrink e p) ∂markLaw.prod normal)=e*(∫ p,density (e*p.2)*B p ∂limitingMarks) := by
  have ii := (scaled_integrable mb bi he).mono_measure (Measure.prod_mono le_rfl ReLUTubeProbability.normal_le_volume)
  have md : Measurable (fun p : Marks => density (e*p.2)) := density_continuous.measurable.comp (measurable_snd.const_mul e)
  have iw := bi.bdd_mul md.aestronglyMeasurable
    (c:=density 0) (ae_of_all _ fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg ..)]; exact density_le _)
  rw [integral_prod _ ii,integral_prod _ iw,←integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => normal_rescale e he (fun w => B (p,w)))

theorem input_integrable {θ : ℝ} {B : Marks → ℝ} (mb : Measurable B) (bi : Integrable B limitingMarks)
    {L : ℕ} (hL : 0<L) (j : Fin L) : Integrable (fun z => B (mark θ z j)) (ReLUExperiment.law L) := by
  have he : 0<physicalScale L := by unfold physicalScale;positivity
  have ii := (scaled_integrable mb bi he).mono_measure (Measure.prod_mono le_rfl ReLUTubeProbability.normal_le_volume)
  exact ((faceChart_law θ).comp (measurePreserving_eval (fun _ : Fin L => SmoothCoercivity.gaussianParam) j)).integrable_comp_of_integrable ii

theorem statistic_integrable {θ : ℝ} {B : Marks → ℝ} (mb : Measurable B) (bi : Integrable B limitingMarks)
    {L : ℕ} (hL : 0<L) : Integrable (@statistic θ B L) (ReLUExperiment.law L) :=
  (integrable_finsetSum _ fun j _ => input_integrable mb bi hL j).const_mul _

theorem statistic_mean_general (θ : ℝ) {B : Marks → ℝ} (mb : Measurable B) (bi : Integrable B limitingMarks)
    {L : ℕ} (hL : 0<L) : (∫ z,statistic θ B z ∂ReLUExperiment.law L)=
      ∫ p,density (physicalScale L*p.2)*B p ∂limitingMarks := by
  let e := physicalScale L
  have he : 0<e := by dsimp [e,physicalScale];positivity
  have ii := (scaled_integrable mb bi he).mono_measure (Measure.prod_mono le_rfl ReLUTubeProbability.normal_le_volume)
  simp_rw [statistic_eq]
  have istrip : Integrable (stripTest (physicalScale L) B) (markLaw.prod normal) := ii.div_const e
  rw [(chartSamples_law θ L).integral_comp' _,empirical_mean _ hL istrip]
  change (∫ p, B (shrink e p)/e ∂markLaw.prod normal)=_
  rw [integral_div,weighted_mean mb bi he,mul_div_cancel_left₀ _ he.ne']

theorem statistic_bound (θ : ℝ) {B : Marks → ℝ} (mb : Measurable B) (bi : Integrable B limitingMarks)
    (pos : ∀ p, 0≤B p) {L : ℕ} (hL : 0<L) :
    (∫ z, statistic θ B z ∂ReLUExperiment.law L) ≤ density 0*(∫ p,B p ∂limitingMarks) := by
  rw [statistic_mean_general θ mb bi hL,←integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg (gaussianPDFReal_nonneg ..) (pos p)) (bi.const_mul _)
  exact ae_of_all _ fun p => mul_le_mul_of_nonneg_right (density_le _) (pos p)

def compactSet (M : ℕ) : Set Marks := {p | p.1 ∈ ReLUCutoff.regular M ∧ |p.2| ≤ M}

theorem compactSet_measurable (M : ℕ) : MeasurableSet (compactSet M) :=
  ((ReLUCutoff.regular_measurable M).preimage measurable_fst).inter
    (measurableSet_le measurable_snd.abs measurable_const)

theorem exhaustive : ∀ᵐ p ∂limitingMarks, ∀ᶠ M : ℕ in atTop, p ∈ compactSet M := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=markLaw) (ν:=volume)).tendsto_ae.eventually
    ReLUCutoff.eventual_regular] with p hp
  exact hp.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop |p.2|)

/-- Simultaneously truncate labels, nondegenerate readouts/tangents, and
the height of the common integrable majorant. -/
def cut (B : Marks → ℝ) (M : ℕ) := compactSet M ∩ {p | B p≤M}

theorem cut_measurable {B : Marks → ℝ} (mb : Measurable B) (M : ℕ) : MeasurableSet (cut B M) :=
  (compactSet_measurable M).inter (measurableSet_le mb measurable_const)

theorem discarded_zero {B : Marks → ℝ} (mb : Measurable B) (bi : Integrable B limitingMarks) (nn : ∀ p,0≤B p) :
    Tendsto (fun M : ℕ => ∫ p in (cut B M)ᶜ,B p ∂limitingMarks) atTop (𝓝 0) := by
  have M (n : ℕ) := (mb.indicator (cut_measurable mb n).compl).aestronglyMeasurable (μ:=limitingMarks)
  have H := tendsto_integral_of_dominated_convergence B M bi (fun n => ae_of_all _ fun p => by
    by_cases h : p∈cut B n <;> simp [h,abs_of_nonneg (nn p),nn p]) (f:=fun _ => (0:ℝ)) (by
      filter_upwards [exhaustive] with p h
      apply tendsto_const_nhds.congr'
      filter_upwards [h,tendsto_natCast_atTop_atTop.eventually_ge_atTop (B p)] with n h hn
      simp [cut,h,hn])
  simpa only [integral_indicator (cut_measurable mb _).compl,integral_zero] using H

end CircleFiniteWidth.ReLUFluxTransfer
