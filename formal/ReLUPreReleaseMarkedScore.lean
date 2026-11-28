module
public import ReLUPreReleaseSelected
public import ReLUPreReleaseScoreMeasurable
public import ReLUPreReleaseScoreBounds
import all ReLUPreReleaseScoreBounds
import all ReLUPreReleasePrimitive
import all ReLUPreReleaseSymmetry
import all ReLUPreReleaseSample
import all ReLUTypicalResidual
import all ReLUFaceSampleWindows
import Mathlib.Tactic

/-! The selected finite-width single-face statistic converges at every
regular mark, including in the presence of sticking before the common zero. -/
@[expose] public section
noncomputable section
open Filter Set Real MeasureTheory CircleFlowPath CircleTangentDrift CircleFiniteMesh
open CircleReLUFaceStability CircleStrataDynamics
open scoped Topology
namespace CircleFiniteWidth.ReLUPreReleaseMarkedScore
open ReLUExperiment ReLUPreReleaseFaces ReLUTubeMeasure ReLUFaceSamples ReLUPreReleaseSample
open ReLUPreReleaseSelected ReLUPreReleaseStrip ReLUFaceSampleWindows ReLUMirroredLocalization
open ReLUUniformTracking ReLUTypicalResidual ReLUProjectedDrift ReLUPreReleaseReduction ReLUBulkExpectation

private theorem hT : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le

theorem score_int {L : ℕ} (i : Fin 3) (d : Bool) (z : Sample L) (j : Fin L)
    (G : Sample L × ℝ → Fin 3 → Fin (L+L) → ℝ) (mg : Measurable G)
    (hg : ∀ᵐ t : ℝ,0<t → ∀ k l, |G (z,t) k l| ≤ 1) :
    IntegrableOn (fun t => W t * scoreDensity i d z j (G (z,t)) t) (Ioc 0 T) := by
  have wm : Continuous W := by unfold W;fun_prop
  have ms := (score_density_measurable i d j mg).comp (measurable_const (a:=z) |>.prodMk measurable_id)
  apply (integrableOn_const (C:=(8:ℝ)) (s:=Ioc 0 T) (hs:=measure_Ioc_lt_top.ne)).mono' (wm.measurable.mul ms).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t g ht
  change |W t * scoreDensity i d z j (G (z,t)) t| ≤ 8
  rw [abs_mul]
  exact (mul_le_mul (W_bound ht.2) (score_density_bound i d z j _ (g ht.1) ht.1.le) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem score_sequence (X : Family) (H : Solves X) (i : Fin 3) (d : Bool) (w : ℕ→ℕ)
    (hw : Tendsto w atTop atTop) (Z : (n : ℕ) → Trajectories (w n)) (P : ∀ n,Physical y (Z n))
    (G : (n : ℕ)→Sample (w n)×ℝ→Fin 3→Fin (w n+w n)→ℝ) (mg : ∀ n,Measurable (G n))
    (rep : ∀ n z,Represents y (SmoothBias.rate false) (Z n false z) (fun t => G n (z,t)))
    (z : (n : ℕ)→Sample (w n)) (good : ∀ n,z n∈typicalSet y (w n)) (j : (n : ℕ)→Fin (w n))
    {p : Marks} (markeq : ∀ n,mark (angle 3 i) (z n) (j n)=p)
    (ha : p.1.1≠0) (hb : p.1.2≠0) (hn : p.2≠0) (edge : |p.2|≠radius0 p.1) :
    Tendsto (fun n => score i d (z n) (j n) (fun t => G n (z n,t))) atTop
      (𝓝 (inside.indicator (response X i d) p)) := by
  have singleton := singleton_eventually i w hw z j markeq hb edge
  by_cases hi : p∈inside
  · rw [indicator_of_mem hi]
    have S := orbit_branch_convergence X H i d w hw Z P z good j markeq ha hb hn
    let J := fun n => particleBySign (j n) p.1.1 (!d)
    let B := fun n => windowBudget (N:=3) 1 (Z n false (z n) 0) (J n)
    let k := offNode i p
    let O := fun n => orbit i false (Z n) (z n) (j n) p.1.1 (!d)
    have rho : Tendsto (fun k => radius y (w k)) atTop (𝓝 0) :=
      (show Tendsto (radius y) atTop (𝓝 0) from tendsto_const_nhds.div_atTop widthRoot_infty).comp hw
    have zlen (n) : length (Z n false (z n) 0) (J n)=sqrt (p.1.1^2+p.1.2^2+(physicalScale (w n)*p.2)^2) := by
      rw [(P n).initial];exact marked_length i _ _ _ (markeq n)
    have za (n) : |Z n false (z n) 0 (J n,0)|=|p.1.1| := by
      rw [(P n).initial];exact signed_abs i _ _ _ (markeq n)
    have small : Tendsto B atTop (𝓝 0) := by
      apply windowBudget_zero 1 w hw
      simp only [zlen,za]
      simpa only [zero_mul,zero_div] using (rho.mul (marked_length_limit w hw p)).div_const |p.1.1|
    have pr : ∀ᶠ n in atTop, |score i d (z n) (j n) (fun t => G n (z n,t))-branch i k d (initGate p) (O n)|≤3*B n/2*T := by
      filter_upwards [hw.eventually (typical_localization (by decide : 3≤3) (by decide) y),
        hw.eventually (window_error (by decide : 3≤3) (by decide) 1),
        other_nodes (by decide : Odd 3) i w hw z j markeq hb _ rho (mirrorBySign p.1.1 (!d)),singleton] with n loc err off one
      let g := fun t => G n (z n,t) i (J n)
      have tracked := tracked_row i d (P n) _ _ (markeq n) ha _ (rep n _) (one.mpr hi)
        (fun t ht => (loc _ (P n) _ (good n) false T hT).tube t (by simpa only [uIcc_of_le hT] using ht))
        off (err _ (P n) _ (good n) false T _)
      have ri := score_int i d (z n) (j n) (G n) (mg n) ((rep n (z n)).mono fun t h ht k l =>
        (abs_of_nonneg ((h ht).1 k l).1).trans_le ((h ht).1 k l).2.1)
      have wi : IntervalIntegrable (fun t => W t * rowChange i k (r i t) (r k t) (initGate p) (g t)) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (ri.congr (tracked.mono fun t ht => congrArg (W t*·) ht.1))
      have ac := CircleReLUFaceStability.normal_ac ((P n).flow false (z n) T hT) (J n) (circleInput 3 i)
      have u := row_integral_error i k d (initGate p) (budget_nn (by decide : 0<3) 1 _ (J n))
        (X:=O n) (g:=g) ac wi
        (tracked.mono fun _ ht => ht.2)
      have e : score i d (z n) (j n) (fun t => G n (z n,t))=
          ∫ t in 0..T,W t*rowChange i k (r i t) (r k t) (initGate p) (g t) := by
        simp only [score,intervalIntegral.integral_of_le hT]
        exact integral_congr_ae (tracked.mono fun t h => congrArg (W t*·) h.1)
      rw [e];exact u
    have dz : Tendsto (fun n => score i d (z n) (j n) (fun t => G n (z n,t))-branch i k d (initGate p) (O n)) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (by simpa using (((small.const_mul 3).div_const 2).mul_const T))
      exact pr
    simpa only [k,O,sub_add_cancel,zero_add] using dz.add S
  · rw [indicator_of_notMem hi]
    apply tendsto_const_nhds.congr'
    filter_upwards [singleton] with n h
    have no := h.not.mpr hi
    simp [score,scoreDensity,no]

end CircleFiniteWidth.ReLUPreReleaseMarkedScore
