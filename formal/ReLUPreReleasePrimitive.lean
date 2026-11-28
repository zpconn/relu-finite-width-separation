module
public import ReLUPreReleaseSymmetry
import all ReLUFaceStability
import Mathlib.Tactic

/-! Comparison between the live gate product along a marked neuron and its
pre-release integrated normal-coordinate primitive. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory CircleReLUFaceStability CircleKink
namespace CircleFiniteWidth.ReLUPreReleaseFaces

def trajectoryDensity (i k : Fin 3) (d : Bool) (h : ℝ) (X : ℝ → ℝ) (t : ℝ) :=
  -v i*sg d*(deriv (fun s => max (X s) 0) t-h*base i k d h t)+
    v k*sg d/2*(deriv X t-base i k d h t)

private theorem cont_base (i k : Fin 3) (d : Bool) (h : ℝ) : Continuous (base i k d h) := by
  unfold base r ReLUResonance.modes;fun_prop

theorem trajectory_integrable (i k : Fin 3) (d : Bool) (h : ℝ) {X : ℝ → ℝ}
    (ac : AbsolutelyContinuousOnInterval X 0 T) :
    IntervalIntegrable (fun t => W t*trajectoryDensity i k d h X t) volume 0 T := by
  have ab := (cont_base i k d h).intervalIntegrable (μ:=volume) 0 T
  have ap := (CircleReLUFaceStability.pos_ac ac).intervalIntegrable_deriv
  have wc : Continuous W := by unfold W;fun_prop
  exact ((((ap.sub (ab.const_mul h)).const_mul _).add
    ((ac.intervalIntegrable_deriv.sub ab).const_mul _)).continuousOn_mul wc.continuousOn)

theorem branch_integral (i k : Fin 3) (d : Bool) (h : ℝ) {X : ℝ → ℝ}
    (ac : AbsolutelyContinuousOnInterval X 0 T) :
    branch i k d h X = ∫ t in 0..T,W t*trajectoryDensity i k d h X t := by
  have wc : Continuous W := by unfold W;fun_prop
  let B := fun t => W t*base i k d h t
  let D := fun t => W t*deriv X t
  let J := fun t => W t*deriv (fun s => max (X s) 0) t
  have ib : IntervalIntegrable B volume 0 T := (wc.mul (cont_base i k d h)).intervalIntegrable _ _
  have id : IntervalIntegrable D volume 0 T := ac.intervalIntegrable_deriv.continuousOn_mul wc.continuousOn
  have ij : IntervalIntegrable J volume 0 T :=
    (CircleReLUFaceStability.pos_ac ac).intervalIntegrable_deriv.continuousOn_mul wc.continuousOn
  have eq (t : ℝ) : W t*trajectoryDensity i k d h X t =
      (-v i*sg d)*(J t-h*B t)+(v k*sg d/2)*(D t-B t) := by
    unfold trajectoryDensity J D B;ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add ((ij.sub (ib.const_mul h)).const_mul _) ((id.sub ib).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ij (ib.const_mul h),intervalIntegral.integral_sub id ib,
    intervalIntegral.integral_const_mul]
  unfold branch
  rw [weighted_eq _ ac,weighted_eq _ (CircleReLUFaceStability.pos_ac ac)]

private theorem v_bound (i : Fin 3) : |v i|≤1 := by fin_cases i <;> norm_num [v]

private theorem W_bound {t : ℝ} (ht : t≤T) : |W t|≤1 := by
  have hb : 0≤b := by have := N3RateData.slow_bounds.2.2.1;unfold b;linarith
  rw [W,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sub_nonneg.mpr ht)

/-- A pointwise velocity defect E costs at most 3E/2 in the signed hidden
row contribution. On a sliding contact the fractional gate is retained. -/
theorem weighted_row_bound (i k : Fin 3) (d : Bool) (h : ℝ) {E : ℝ} (_nn : 0≤E)
    {X g : ℝ → ℝ} (ac : AbsolutelyContinuousOnInterval X 0 T)
    (ode : ∀ᵐ t ∂volume.restrict (Ioc 0 T), GateAt (X t) (g t) ∧ DifferentiableAt ℝ X t ∧
      |deriv X t-sg d*(r k t/6-g t*r i t/3)| ≤ E) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      |W t*(rowChange i k (r i t) (r k t) h (g t)-trajectoryDensity i k d h X t)| ≤ 3*E/2 := by
  have hT : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le
  have ap := CircleReLUFaceStability.pos_ac ac
  filter_upwards [ode,ae_restrict_of_ae ap.ae_differentiableAt,
    ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hode hp ht
  obtain ⟨ad,dx,err⟩ := hode
  have dp := (CircleReLUFaceStability.relu_deriv dx.hasDerivAt (hp (by
    rw [uIcc_of_le hT];exact ⟨ht.1.le,ht.2⟩)) ad).deriv
  let w := sg d*(r k t/6-g t*r i t/3)
  have eq : rowChange i k (r i t) (r k t) h (g t)-trajectoryDensity i k d h X t =
    sg d*(v i*g t-v k/2)*(deriv X t-w) := by
    rw [primitive_pointwise i k d (r i t) (r k t) h (g t) w (g t*w) rfl rfl]
    unfold trajectoryDensity base;rw [dp];dsimp [w];ring
  have hg : |g t|≤1 := by rw [abs_of_nonneg ad.1];exact ad.2.1
  have fac : |v i*g t-v k/2| ≤ 3/2 := by
    have hh := abs_sub_le (v i*g t) 0 (v k/2)
    simp only [sub_zero,zero_sub,abs_neg,abs_div,abs_mul] at hh
    norm_num at hh
    linarith [v_bound k, mul_le_mul (v_bound i) hg (abs_nonneg _) zero_le_one]
  rw [eq,abs_mul,abs_mul,abs_mul,show |sg d|=1 by cases d <;> norm_num [sg],one_mul]
  exact (mul_le_mul (W_bound ht.2) (mul_le_mul fac err (abs_nonneg _) (by norm_num))
    (by positivity) zero_le_one).trans_eq (by ring)

theorem row_integral_error (i k : Fin 3) (d : Bool) (h : ℝ) {E : ℝ} (nn : 0≤E)
    {X g : ℝ → ℝ} (ac : AbsolutelyContinuousOnInterval X 0 T)
    (integrable : IntervalIntegrable (fun t => W t*rowChange i k (r i t) (r k t) h (g t)) volume 0 T)
    (ode : ∀ᵐ t ∂volume.restrict (Ioc 0 T), GateAt (X t) (g t) ∧ DifferentiableAt ℝ X t ∧
      |deriv X t-sg d*(r k t/6-g t*r i t/3)| ≤ E) :
    |(∫ t in 0..T,W t*rowChange i k (r i t) (r k t) h (g t))-branch i k d h X| ≤ 3*E/2*T := by
  rw [branch_integral i k d h ac,←intervalIntegral.integral_sub integrable (trajectory_integrable i k d h ac)]
  have hT : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le
  let F := fun t => W t*(rowChange i k (r i t) (r k t) h (g t)-trajectoryDensity i k d h X t)
  have bd : ∀ᵐ t ∂volume.restrict (uIoc 0 T), ‖F t‖ ≤ 3*E/2 := by
    rw [uIoc_of_le hT]
    exact weighted_row_bound i k d h nn ac ode
  have lim := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    ((ae_restrict_iff' measurableSet_uIoc).mp bd)
  simpa only [F,Real.norm_eq_abs,sub_zero,abs_of_nonneg hT,←mul_sub] using lim

end CircleFiniteWidth.ReLUPreReleaseFaces
