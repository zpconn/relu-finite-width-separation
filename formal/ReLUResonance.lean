module
public import N3RateData
public import SmoothStaticAtom
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all N3RateData
import all SmoothStaticAtom
import all MirrorParity
import all CircleEscape
import Mathlib.Tactic

/-! The true initial three-node Gram has a common squared-readout coefficient
on a single-active-node sector. The sign conventions are residual = output −
target and antisymmetric projection = node 1 minus node 2. -/
@[expose] public section
noncomputable section
open Filter Real Set MeasureTheory MirrorParity
open CircleFiniteWidth.N3RateData CircleFiniteWidth.SmoothStaticAtom
namespace CircleFiniteWidth.ReLUResonance

def R (a b t : ℝ) := -exp (-a*t) + (1/2)*exp (-b*t)
def zeroTime (a b : ℝ) := log 2/(a-b)

theorem time_pos {a b : ℝ} (h:b<a) : 0<zeroTime a b :=
  div_pos (log_pos (by norm_num)) (sub_pos.mpr h)

theorem residual_factor (a b t : ℝ) : R a b t = exp (-b*t)*(1/2-exp (-(a-b)*t)) := by
  unfold R;rw [mul_sub,←exp_add];ring_nf

theorem root_exp {a b : ℝ} (h:b<a) : exp (-(a-b)*zeroTime a b) = 1/2 := by
  rw [zeroTime,show -(a-b)*(log 2/(a-b)) = -log 2 by field_simp [(sub_pos.mpr h).ne'],
    exp_neg,exp_log (by norm_num : (0:ℝ)<2)]
  ring

theorem residual_at_root {a b : ℝ} (h : b<a) : R a b (zeroTime a b)=0 := by
  rw [residual_factor,root_exp h,sub_self,mul_zero]

theorem residual_deriv {a b : ℝ} (h : b<a) :
    HasDerivAt (R a b) ((a-b)/2*exp (-b*zeroTime a b)) (zeroTime a b) := by
  have d (c : ℝ) := ((hasDerivAt_id (zeroTime a b)).const_mul (-c)).exp
  have v := (d a).neg.add ((d b).const_mul (1/2))
  apply v.congr_deriv
  have r := residual_at_root h
  unfold R at r
  simp only [id_eq,mul_one] at *
  linear_combination -a*r

/-- Integral in the initial-Gram Duhamel term after testing the reflected
residual difference. -/
def driveIntegral (a b : ℝ) :=
  ∫ t in 0..zeroTime a b, exp (-b*(zeroTime a b-t))*R a b t

theorem drive_integral {a b : ℝ} (h : b<a) :
    driveIntegral a b = exp (-b*zeroTime a b)*(log 2-1)/(2*(a-b)) := by
  let T := zeroTime a b
  have factor (t : ℝ) : exp (-b*(zeroTime a b-t))*R a b t =
      exp (-b*T)*(1/2-exp (t*(-(a-b)))) := by
    rw [residual_factor,←mul_assoc,←exp_add]
    dsimp only [T]
    congr 2 <;> ring
  unfold driveIntegral
  simp_rw [factor]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous (fun t : ℝ => exp (t*(-(a-b))))).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_comp_mul_right Real.exp
    (neg_ne_zero.mpr (sub_pos.mpr h).ne'),integral_exp]
  rw [show zeroTime a b * -(a-b) = -(a-b)*zeroTime a b by ring, root_exp h]
  simp only [sub_zero,zero_mul,exp_zero,smul_eq_mul]
  dsimp [T,zeroTime]
  field_simp [(sub_pos.mpr h).ne'];ring

theorem drive_neg {a b : ℝ} (h : b<a) : driveIntegral a b < 0 := by
  rw [drive_integral h]
  have hlog : log 2 < 1 := by linarith [Real.log_lt_sub_one_of_pos (x:=2) (by norm_num) (by norm_num)]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (exp_pos _) (by linarith)) (by linarith)

theorem rate_orders : rate1 (1/2)<rate0 (1/2) ∧ rate0 2<rate1 2 := by
  obtain ⟨h0,_,_,h1,_⟩ := slow_bounds
  obtain ⟨_,f0,f1,_,_⟩ := fast_bounds
  exact ⟨by linarith,by linarith⟩

def sector (i : Fin 3) (w : Plane) : Prop := ∀ j : Fin 3, 0 < dot w (circleGrid 3 j) ↔ j=i

private theorem grid_unit (i : Fin 3) : dot (circleGrid 3 i) (circleGrid 3 i) = 1 := by
  change cos _*cos _ + sin _*sin _ = 1
  simpa only [←sq,add_comm] using sin_sq_add_cos_sq ((2*π/(3:ℕ))*i.val)

theorem sector_atom {i : Fin 3} {w : Plane} (hs : sector i w) (τ a : ℝ) (j k : Fin 3) :
    raw .frozen τ (a,w) (circleGrid 3 j) (circleGrid 3 k) =
      if j=i ∧ k=i then (dot w (circleGrid 3 i))^2+τ*a^2 else 0 := by
  simp only [raw,Model.site,kernel,globalFrozen,frozen_slope]
  simp only [val,frozenSite,hs j,hs k]
  by_cases hj : j=i <;> by_cases hk : k=i <;> simp [hj,hk,grid_unit,pow_two]

def modes (a b t : ℝ) (i : Fin 3) := -exp (-a*t) -
  exp (-b*t)*(circleGrid 3 i).1

def atomAction (τ : ℝ) (p : Param) (r : Fin 3 → ℝ) (i : Fin 3) :=
  (∑ j,raw .frozen τ p (circleGrid 3 i) (circleGrid 3 j)*r j)/3

theorem reflected_modes (a b t : ℝ) : modes a b t 1 = R a b t ∧ modes a b t 2 = R a b t := by
  have c1 : (circleGrid 3 1).1 = -(1:ℝ)/2 := by
    simp only [circleGrid,CircleEscape.gridPoint]
    norm_num only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat,mul_one]
    rw [ show 2*π/3=π-π/3 by ring, Real.cos_pi_sub,Real.cos_pi_div_three]
  have c2 : (circleGrid 3 2).1 = -(1:ℝ)/2 := by
    simp only [circleGrid,CircleEscape.gridPoint]
    change cos (2*π/(3:ℝ)*(2:ℝ)) = -1/2
    rw [show (2*π/3)*2=π+π/3 by ring,Real.cos_add,Real.cos_pi,Real.sin_pi,Real.cos_pi_div_three]
    ring
  constructor <;> simp only [modes,R,c1,c2] <;> ring

theorem sector_action {w : Plane} (hs : sector 1 w) (τ a : ℝ) (r : Fin 3 → ℝ) :
    atomAction τ (a,w) r 1 - atomAction τ (a,w) r 2 =
      ((dot w (circleGrid 3 1))^2 + τ*a^2)*r 1/3 := by
  simp [atomAction,sector_atom hs]

/-- The (v=e_1-e_2) projected contribution of a single pair before dividing
by the number of independent pairs and by the small parameter. -/
def influence (a b τ : ℝ) (p : Param) := -(∫ t in 0..zeroTime a b,
  exp (-b*(zeroTime a b-t))*(atomAction τ p (modes a b t) 1 - atomAction τ p (modes a b t) 2))

theorem sector_influence {w : Plane} (hs : sector 1 w) (a b τ A : ℝ) :
    influence a b τ (A,w) = -driveIntegral a b/3*((dot w (circleGrid 3 1))^2 + τ*A^2) := by
  unfold influence driveIntegral
  simp_rw [sector_action hs, (reflected_modes a b _).1]
  let h := (dot w (circleGrid 3 1))^2 + τ*A^2
  have eq (t : ℝ) : exp (-b*(zeroTime a b-t))*(h*R a b t/3) =
      (h/3)*(exp (-b*(zeroTime a b-t))*R a b t) := by ring
  change -(∫ t in 0..zeroTime a b, exp (-b*(zeroTime a b-t))*(h*R a b t/3)) = _
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul]
  dsimp [h];ring


def staticProjection {L : ℕ} (a b τ ε : ℝ) (z : Fin L → Param) :=
  (∑ j, influence a b τ (z j))/((L:ℝ)*ε)

/-- Given the hidden coordinates and the out-of-sector readouts, the
remaining variables occur with exactly one common deterministic coefficient. -/
theorem static_affine {L : ℕ} (S : Finset (Fin L)) (a b τ ε : ℝ)
    (w : Fin L → Plane) (A : Fin L → ℝ) (hs : ∀ j ∈ S, sector 1 (w j)) :
    staticProjection a b τ ε (fun j => (A j,w j)) =
    staticProjection a b τ ε (fun j => (if j ∈ S then 0 else A j,w j)) +
      (-driveIntegral a b*τ/(3*(L:ℝ)*ε)) * ∑ j ∈ S, (A j)^2 := by
  classical
  let c := -driveIntegral a b*τ/3
  have each (j : Fin L) : influence a b τ (A j,w j) =
      influence a b τ (if j∈S then 0 else A j,w j) + (if j∈S then c*(A j)^2 else 0) := by
    by_cases hj : j∈S
    · simp only [ite_eq_left hj,sector_influence (hs j hj)];dsimp [c];ring
    · simp [hj]
  unfold staticProjection
  simp_rw [each,Finset.sum_add_distrib]
  rw [Finset.sum_ite_mem,Finset.univ_inter,←Finset.mul_sum,add_div]
  dsimp [c];ring

theorem common_coefficient_positive {L : ℕ} (hL : 0<L) {a b τ ε : ℝ}
    (hab : b<a) (hτ : 0<τ) (hε : 0<ε) :
    0 < -driveIntegral a b*τ/(3*(L:ℝ)*ε) := by
  exact div_pos (mul_pos (neg_pos.mpr (drive_neg hab)) hτ) (by positivity)

/-- Simultaneity of the two finite-sector velocity roots forces the two
physical residual coordinates to agree at that time. -/
theorem at_common_root {u v : ℝ → ℝ} {t : ℝ} (hA : v t=0) (hB : 2*u t-v t=0) :
    u t-v t=0 := by linarith

/-- Localization at a random common crossing, combined with a bound on the
Lipschitz seminorm of the antisymmetric residual, gives a quadratic error at
the population crossing. -/
theorem common_root_error {u v : ℝ → ℝ} {T t D K ε : ℝ}
    (hA : v t=0) (hB : 2*u t-v t=0) (hL : |(u T-v T)-(u t-v t)| ≤ K*ε*|T-t|)
    (hT : |T-t| ≤ D*ε) (hK : 0≤K) (hε : 0<ε) :
    |(u T-v T)/ε| ≤ K*D*ε := by
  rw [at_common_root hA hB,sub_zero] at hL
  rw [abs_div,abs_of_pos hε,div_le_iff₀ hε]
  exact hL.trans ((mul_le_mul_of_nonneg_left hT (mul_nonneg hK hε.le)).trans_eq (by ring))

/-- This anti-concentration step does not require independent error and
signal. Both may depend on the complete physical trajectory. -/
theorem small_ball_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z E : Ω → ℝ) {δ : ℝ} :
    μ {ω | |Z ω+E ω|≤δ} ≤ μ {ω | δ < |E ω|} + μ {ω | |Z ω|≤2*δ} := by
  apply (measure_mono (t:= {ω | δ < |E ω|} ∪ {ω | |Z ω|≤2*δ}) ?_).trans (measure_union_le _ _)
  intro ω h
  by_cases he : δ < |E ω|
  · exact Or.inl he
  · apply Or.inr
    calc |Z ω| = |(Z ω+E ω)-E ω| := by ring_nf
         _ ≤ |Z ω+E ω|+|E ω| := abs_sub _ _
         _ ≤ 2*δ := by linarith [le_of_not_gt he,show |Z ω+E ω|≤δ from h]

end CircleFiniteWidth.ReLUResonance
