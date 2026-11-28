module
public import ReLUFluxTransfer
import all ReLUPhysicalMarks
import all ReLUUnboundedMarks
import Mathlib.Tactic

/-! L¹ concentration of the canonical marked statistic for every integrable
test, including the polynomially weighted three-node fluctuation test. -/
@[expose] public section
noncomputable section
open Classical Set Filter MeasureTheory Real ProbabilityTheory
open scoped Topology
namespace CircleFiniteWidth.ReLUFluxTransfer
open ReLUTubeMeasure ReLUExperiment

theorem canonical_L1 (θ : ℝ) (F : Marks→ℝ) (mf : Measurable F) (fi : Integrable F limitingMarks) :
    Tendsto (fun L : ℕ => ∫ z, |statistic θ F z-density 0*(∫ p,F p ∂limitingMarks)| ∂law L)
      atTop (𝓝 0) := by
  let B := fun p => |F p|
  let A := density 0*(∫ p,F p ∂limitingMarks)
  have dpos : 0≤density 0 := gaussianPDFReal_nonneg ..
  have tail := (discarded_zero mf.abs fi.abs (fun p => abs_nonneg (F p))).const_mul (density 0)
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨M,hM⟩ := (tail.eventually_lt_const (show density 0*0<ε/4 by linarith)).exists
  let S := cut B M
  have ms : MeasurableSet S := cut_measurable mf.abs M
  let f := S.indicator F
  let k := Sᶜ.indicator F
  let g := Sᶜ.indicator B
  have m : Measurable f := mf.indicator ms
  have i : Integrable f limitingMarks := fi.indicator ms
  have ci : Integrable k limitingMarks := fi.indicator ms.compl
  have mi : Integrable g limitingMarks := fi.abs.indicator ms.compl
  have top (p) : |f p|≤(M:ℝ) := by
    by_cases h : p∈S
    · rw [show f p=F p from indicator_of_mem h _];exact h.2
    · simp [f,h]
  have i2 : Integrable (fun p => f p^2) limitingMarks := by
    simpa only [sq] using i.bdd_mul m.aestronglyMeasurable (c:=(M:ℝ)) (ae_of_all _ top)
  let a := density 0*(∫ p,f p ∂limitingMarks)
  let D := density 0*(∫ p,g p ∂limitingMarks)
  have small : D<ε/4 := by simpa [D,g,S,B,integral_indicator ms.compl] using hM
  have split (p) : F p=f p+k p := by by_cases h : p∈S <;> simp [f,k,h]
  have ga (p) : g p=|k p| := by by_cases h : p∈S <;> simp [k,g,B,h]
  have diff : |a-A|≤D := by
    have E : (∫ p,F p ∂limitingMarks)=(∫ p,f p ∂limitingMarks)+∫ p,k p ∂limitingMarks := by
      rw [←integral_add i ci];exact integral_congr_ae (ae_of_all _ split)
    dsimp only [a,A,D]
    rw [E,mul_add,sub_add_cancel_left,abs_neg,abs_mul,abs_of_nonneg dpos]
    apply mul_le_mul_of_nonneg_left _ dpos
    simpa only [Real.norm_eq_abs,ga] using (norm_integral_le_integral_norm (μ:=limitingMarks) k)
  have bounded := physical_mark_limit θ f m M top i i2
  filter_upwards [eventually_gt_atTop (0:ℕ),bounded.eventually_lt_const (show (0:ℝ)<ε/4 by positivity)] with L hL h
  have sg (z : Sample L) : |statistic θ F z-statistic θ f z| ≤ statistic θ g z := by
    let d := ((L:ℝ)*physicalScale L)⁻¹
    have nn : 0≤d := by dsimp [d,physicalScale];positivity
    change |d*(∑ j,F (mark θ z j))-d*(∑ j,f (mark θ z j))|≤d*(∑ j,g (mark θ z j))
    rw [←mul_sub,abs_mul,abs_of_nonneg nn]
    apply mul_le_mul_of_nonneg_left _ nn
    rw [←Finset.sum_sub_distrib]
    have eq (j) : F (mark θ z j)-f (mark θ z j)=k (mark θ z j) := by rw [split,add_sub_cancel_left]
    simp only [eq,ga]
    exact Finset.abs_sum_le_sum_abs ..
  have ig : Integrable (fun z : Sample L => statistic θ g z) (law L) := statistic_integrable (θ:=θ) (mf.abs.indicator ms.compl) mi hL
  have idiff : Integrable (fun z : Sample L => |statistic θ f z-a|) (law L) := ((statistic_integrable (θ:=θ) m i hL).sub (integrable_const a)).abs
  have cap := integral_mono_of_nonneg (μ:=law L) (ae_of_all _ (fun _ => abs_nonneg _))
    ((ig.add idiff).add (integrable_const |a-A|)) (ae_of_all _ (fun z => by
      change |statistic θ F z-A| ≤ statistic θ g z+|statistic θ f z-a|+|a-A|
      linarith only [abs_sub_le (statistic θ F z) (statistic θ f z) A,
        abs_sub_le (statistic θ f z) a A,sg z]))
  simp only [Pi.add_apply] at cap
  have both : Integrable (fun z : Sample L => statistic θ g z+|statistic θ f z-a|) (law L) := ig.add idiff
  change (∫ z,|statistic θ F z-A| ∂law L)≤∫ z,statistic θ g z+|statistic θ f z-a|+|a-A| ∂law L at cap
  rw [integral_add both (integrable_const _),integral_add ig idiff,integral_const,
    probReal_univ,one_smul] at cap
  have gnn (p) : 0≤g p := (ga p).symm ▸ abs_nonneg (k p)
  have gcap := statistic_bound θ (mf.abs.indicator ms.compl) mi gnn hL
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  change (∫ z, |statistic θ F z-A| ∂law L)<ε
  change (∫ z, |statistic θ f z-a| ∂law L)<ε/4 at h
  change (∫ z,statistic θ g z ∂law L)≤D at gcap
  linarith only [cap,h,gcap,diff,small,he]

end CircleFiniteWidth.ReLUFluxTransfer
