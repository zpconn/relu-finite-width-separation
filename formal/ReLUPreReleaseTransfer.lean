module
public import ReLUPreReleaseMarkedScore
public import ReLUSplitEvent
import all ReLUFluxTransfer
import all ReLUPreReleaseSymmetry
import all ReLUPreReleaseStrip
import all ReLUPreReleaseMarkedScore
import Mathlib.Tactic

/-! Replacement of the true one-face sample scores by the deterministic
three-node pre-release primitive in the scaled empirical Gaussian sum. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory CircleFiniteMesh
open scoped Topology
namespace CircleFiniteWidth.ReLUPreReleaseTransfer
open ReLUExperiment ReLUPreReleaseFaces ReLUPreReleaseSample ReLUPreReleaseSelected ReLUPreReleaseStrip
open ReLUPreReleaseMarkedScore ReLUPreReleaseReduction ReLUFluxTransfer ReLUTubeMeasure
open ReLUBulkExpectation ReLUMirroredLocalization ReLUUniformTracking ReLUProjectedDrift

abbrev Kernel (L : ℕ) := Sample L × ℝ → Fin 3 → Fin (L+L) → ℝ
def sampleScore (G : (L : ℕ)→Kernel L) (i : Fin 3) (d : Bool) : Scores :=
  fun n j z => (1/4:ℝ)*(z j).1^2*score i d z j (fun t => G (n+1) (z,t))
def limitScore (X : Family) (i : Fin 3) (d : Bool) (p : Marks) :=
  inside.indicator weight p*response X i d p

theorem limit_meas (X : Family) (mx : ∀ i d,Measurable (Function.uncurry (X i d))) (i : Fin 3) (d : Bool) :
    Measurable (limitScore X i d) := ((by unfold weight;fun_prop : Measurable weight).indicator mInside).mul (response_measurable X mx i d)

theorem weight_bd (p : Marks) : |weight p|≤ReLUCutoff.markWeight p.1 ^2 := by
  rw [weight,abs_of_nonneg (by positivity)]
  unfold ReLUCutoff.markWeight
  nlinarith only [sq_abs p.1.1,sq_nonneg p.1.1,sq_nonneg |p.1.2|,abs_nonneg p.1.1,abs_nonneg p.1.2,
    mul_nonneg (abs_nonneg p.1.1) (abs_nonneg p.1.2)]

theorem major_nn (p : Marks) : 0 ≤ major p := indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem limit_dom (X : Family) (lx : ∀ i d p,LipschitzWith 1 (X i d p)) (i : Fin 3) (d : Bool) (p : Marks) :
    |limitScore X i d p|≤ major p*(3*T) := by
  have t0 : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le
  by_cases hp : p∈inside
  · rw [limitScore,indicator_of_mem hp,major,indicator_of_mem (inside_wide hp),abs_mul]
    exact mul_le_mul (weight_bd p) (response_bound lx i d p) (abs_nonneg _) (sq_nonneg _)
  · simp only [limitScore,indicator_of_notMem hp,zero_mul,abs_zero]
    exact mul_nonneg (major_nn _) (by positivity)

theorem limit_int (X : Family) (mx : ∀ i d,Measurable (Function.uncurry (X i d)))
    (lx : ∀ i d p,LipschitzWith 1 (X i d p)) (i : Fin 3) (d : Bool) :
    Integrable (limitScore X i d) limitingMarks :=
  (major_integrable.mul_const (3*T)).mono' (limit_meas X mx i d).aestronglyMeasurable (ae_of_all _ (limit_dom X lx i d))

theorem sample_meas (G : (L : ℕ)→Kernel L) (mg : ∀ L,Measurable (G L)) (i : Fin 3) (d : Bool)
    (n : ℕ) (j : Fin (n+1)) : Measurable (sampleScore G i d n j) :=
  (((measurable_pi_apply j).fst.pow_const 2).const_mul _).mul (score_measurable i d j (mg _))

theorem sample_dom (G : (L : ℕ)→Kernel L)
    (bd : ∀ L z,∀ᵐ t : ℝ,0<t → ∀ l j, |G L (z,t) l j|≤1) (i : Fin 3) (d : Bool) :
    ∀ᶠ n in atTop,∀ j z, |sampleScore G i d n j z|≤ major (mark (angle 3 i) z j)*(8*T) := by
  have t0 : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le
  have little := ((scale_limits.2.1.comp (tendsto_add_atTop_nat 1)).const_mul C).eventually_le_const
    (show C*0 < 1/2 by norm_num)
  filter_upwards [little] with n hn
  intro j z
  let p := mark (angle 3 i) z j
  change |weight p*score i d z j _|≤_
  by_cases ss : marked (CircleFlowPath.circleInput 3) (radius ReLUPreRelease.target (n+1)) (z j)={i}
  · have wide := wide_of_mem i z j hn (by rw [ss];exact Finset.mem_singleton_self _)
    rw [abs_mul,major,indicator_of_mem wide]
    exact mul_le_mul (weight_bd p) (score_bound i d z j _ (bd _ _)) (abs_nonneg _) (sq_nonneg _)
  · simp only [score,scoreDensity,ss,ite_false,mul_zero,intervalIntegral.integral_zero,abs_zero]
    exact mul_nonneg (major_nn _) (by positivity)

theorem replace_L1 (X : Family) (H : Solves X) (mx : ∀ i d,Measurable (Function.uncurry (X i d)))
    (lx : ∀ i d p,LipschitzWith 1 (X i d p)) (Z : (L : ℕ)→Trajectories L) (P : ∀ L,Physical y (Z L))
    (G : (L : ℕ)→Kernel L) (mg : ∀ L,Measurable (G L))
    (rep : ∀ L z,Represents y (SmoothBias.rate false) (Z L false z) (fun t => G L (z,t)))
    (i : Fin 3) (d : Bool) :
    Tendsto (fun n => ∫ z, |mass (sampleScore G i d n) z-statistic (angle 3 i) (limitScore X i d) z| ∂law (n+1)) atTop (𝓝 0) := by
  have t0 : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le
  apply (score_transfer (angle 3 i) (sampleScore G i d) (sample_meas G mg i d) (limitScore X i d)
    (limit_meas X mx i d) (limit_int X mx lx i d) (fun n => typicalSet y (n+1))
    (fun n => typicalSet_measurable y (Nat.succ_pos n)) ((ReLUSplitEvent.typical_failure_zero y).comp (tendsto_add_atTop_nat 1))
    (fun p => major p*(8*T)) (mMajor.mul_const _) (major_integrable.mul_const _) (fun p => mul_nonneg (major_nn _) (by positivity))
    (sample_dom G (fun L z => (rep L z).mono fun t h ht l j => (abs_of_nonneg ((h ht).1 l j).1).trans_le ((h ht).1 l j).2.1) i d) ?_).1
  intro M
  filter_upwards [regular_marks,boundary_null] with p reg edge
  intro _
  have unif := fixed_mark_uniform (θ:=angle 3 i) (p:=p) (G:=fun n => typicalSet y (n+1))
    (d:=fun n j z => sampleScore G i d n j z-limitScore X i d p) (by
      intro a ha j z good markeq
      let w := fun k => a k+1
      have hw : Tendsto w atTop atTop := (tendsto_add_atTop_nat 1).comp ha
      have as := score_sequence X H i d w hw (fun k => Z (w k)) (fun k => P (w k)) (fun k => G (w k))
        (fun _ => mg _) (fun _ => rep _) z good j markeq reg.1 reg.2.1 reg.2.2 edge
      have unit (k) : (z k (j k)).1=p.1.1 := (mark_first _ _ _).symm.trans (congrArg (fun x : Marks => x.1.1) (markeq k))
      have id : weight p*inside.indicator (response X i d) p=limitScore X i d p := by
        by_cases hp : p∈inside <;> simp [hp,limitScore]
      have dif := (as.const_mul (weight p)).sub_const (limitScore X i d p)
      rw [id,sub_self] at dif
      simpa only [sampleScore,unit,weight] using dif)
  exact unif

end CircleFiniteWidth.ReLUPreReleaseTransfer
