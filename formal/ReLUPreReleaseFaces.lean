module
public import ReLUFaceWindows
public import ReLUResonance
import all ReLUResonance
import all N3RateData
import all ReLUFaceStability
import all ThroughSelection
import Mathlib.Tactic

/-! Reflection of the pre-release vector response at the slow three-node
resonance. An oriented face has one active off-face neighbor. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory CircleReLUFaceStability
open scoped Topology
namespace CircleFiniteWidth.ReLUPreReleaseFaces
open ReLUResonance N3RateData MirrorParity

def a := rate0 (1/2)
def b := rate1 (1/2)
def T := zeroTime a b
def r (i : Fin 3) (t : ℝ) := modes a b t i
def sg (d : Bool) : ℝ := if d then 1 else -1
def left (k : Fin 3) (d : Bool) (t : ℝ) := sg d * (r k t/6)
def right (i k : Fin 3) (d : Bool) (t : ℝ) := sg d * (r k t/6-r i t/3)
def swap : Equiv.Perm (Fin 3) := Equiv.swap 1 2
def v (i : Fin 3) : ℝ := (if i=1 then 1 else 0) - (if i=2 then 1 else 0)

theorem swap_mode (i : Fin 3) (t : ℝ) : r (swap i) t = r i t := by
  fin_cases i <;> simp [r,swap,Equiv.swap_apply_def,(reflected_modes a b t).1,(reflected_modes a b t).2]

theorem swap_v (i : Fin 3) : v (swap i) = -v i := by
  fin_cases i <;> norm_num [swap,Equiv.swap_apply_def,v,Fin.isValue]

private theorem r0 (t : ℝ) : r 0 t= -exp (-a*t)-exp (-b*t) := by
  simp [r,modes,circleGrid,CircleEscape.gridPoint]

private theorem r_other {i : Fin 3} (hi : i≠0) (t : ℝ) : r i t = R a b t := by
  fin_cases i <;> simp_all [r,(reflected_modes a b t).1,(reflected_modes a b t).2]

theorem weak {t : ℝ} (ht : t ≤ T) : R a b t ≤ 0 := by
  have ord : b<a := rate_orders.1
  have e : exp (-(a-b)*T) ≤ exp (-(a-b)*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith))
  rw [show exp (-(a-b)*T) = 1/2 from root_exp ord] at e
  rw [residual_factor]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)

theorem node_nonpos (i : Fin 3) {t : ℝ} (ht : t ≤ T) : r i t ≤ 0 := by
  by_cases hi : i=0
  · rw [hi,r0];linarith [exp_pos (-a*t),exp_pos (-b*t)]
  · rw [r_other hi];exact weak ht

private theorem r_le_weak (i : Fin 3) (t : ℝ) : r i t ≤ R a b t := by
  by_cases hi : i=0
  · rw [hi,r0,R];linarith [exp_pos (-b*t)]
  · rw [r_other hi]

/-- Every oriented slow N=3 face has just one regular window before t*.
The only omitted initial level is zero on a repelling face. -/
theorem regular (i k : Fin 3) (ik : i≠k) (d : Bool) {ζ t : ℝ} (hz : ζ≠0) (ht : t≤T) :
    Regular (left k d) (right i k d) ζ 0 t := by
  cases d with
  | false =>
    apply Regular.inward
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
    simp [left,right,sg]
    linarith [node_nonpos i (hs.2.trans ht)]
  | true =>
    by_cases hk : k=0
    · apply Regular.throughLeft
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
      have hp : exp (-a*s)≤exp (-b*s) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg rate_orders.1.le) hs.1.le)
      simp [right,sg]
      have hi : i≠0 := by simpa only [hk] using ik
      rw [r_other hi,hk,r0,R]
      linarith [exp_pos (-b*s)]
    · apply Regular.repel _ hz
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
      have hk' := node_nonpos k (hs.2.trans ht)
      have hi := r_le_weak i s
      rw [←r_other hk] at hi
      simp [left,right,sg]
      exact ⟨by linarith,by linarith⟩

/-- Reflection leaves normal labels unchanged. The reflected ordered face has
the same two side velocities and therefore the same pre-release trajectory
for every nonzero initial label. -/
theorem reflected_path (i k : Fin 3) (ik : i≠k) (d : Bool) {X Y : ℝ → ℝ} {ζ : ℝ}
    (hz : ζ≠0) (x0 : X 0=ζ) (y0 : Y 0=ζ)
    (x : ∀ t ∈ Icc 0 T, Window (left k d) (right i k d) X 0 t 0)
    (y : ∀ t ∈ Icc 0 T, Window (left (swap k) d) (right (swap i) (swap k) d) Y 0 t 0) :
    EqOn X Y (Icc 0 T) := by
  intro t ht
  have eqL : left (swap k) d=left k d := by funext s;simp only [left,swap_mode]
  have eqR : right (swap i) (swap k) d=right i k d := by funext s;simp only [right,swap_mode]
  have py := y t ht
  rw [eqL,eqR] at py
  have lim := regular_convergence (Y:=Y) (X:=fun _ : ℕ => X) (E:=fun _=>0) ht.1
    (by unfold left r modes;fun_prop) (by unfold right r modes;fun_prop)
    (y0 ▸ regular i k ik d hz ht.2) (fun _ => x t ht) py (fun _ => le_rfl) tendsto_const_nhds
    (by rw [x0,y0]; exact tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds lim


def W (t : ℝ) := exp (-b*(T-t))

/-- Position-only integration by parts on the path. -/
def weighted (X : ℝ → ℝ) := W T*X T-W 0*X 0-∫ s in 0..T,deriv W s*X s

def base (i k : Fin 3) (d : Bool) (h : ℝ) (t : ℝ) :=
  sg d*(r k t/6-h*r i t/3)

def branch (i k : Fin 3) (d : Bool) (h : ℝ) (X : ℝ → ℝ) :=
  let B := (∫ t in 0..T,W t*base i k d h t);
  -v i*sg d*(weighted (fun t => max (X t) 0)-h*B)+
    v k*sg d/2*(weighted X-B)

theorem weighted_eq (X : ℝ → ℝ) (ac : AbsolutelyContinuousOnInterval X 0 T) :
    weighted X=∫ t in 0..T,W t*deriv X t := by
  have hc : ContDiff ℝ 1 W := by unfold W;fun_prop
  exact (hc.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul ac).symm

theorem weighted_congr {X Y : ℝ → ℝ} (eq : EqOn X Y (Icc 0 T)) : weighted X=weighted Y := by
  have ht : 0≤T := (time_pos rate_orders.1).le
  unfold weighted
  rw [eq (right_mem_Icc.mpr ht),eq (left_mem_Icc.mpr ht)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t hm
  exact congrArg (deriv W t * ·) (eq (by simpa [uIcc_of_le ht] using hm))

/-- The reflected orientation flips the raw row projection. The equality
allows independent choices of the two hard-face solutions. -/
theorem branch_reflection (i k : Fin 3) (ik : i≠k) (d : Bool) (h : ℝ) {X Y : ℝ → ℝ} {ζ : ℝ}
    (hz : ζ≠0) (x0 : X 0=ζ) (y0 : Y 0=ζ)
    (x : ∀ t ∈ Icc 0 T, Window (left k d) (right i k d) X 0 t 0)
    (y : ∀ t ∈ Icc 0 T, Window (left (swap k) d) (right (swap i) (swap k) d) Y 0 t 0) :
    branch (swap i) (swap k) d h Y = -branch i k d h X := by
  have eq := reflected_path i k ik d hz x0 y0 x y
  have em : EqOn (fun t => max (X t) 0) (fun t => max (Y t) 0) (Icc 0 T) :=
    fun _ ht => congrArg (fun u : ℝ => max u 0) (eq ht)
  have eb : base (swap i) (swap k) d h=base i k d h := by funext t;simp only [base,swap_mode]
  simp only [branch,swap_v,eb,←weighted_congr eq,←weighted_congr em];ring

/-- Algebraic force of the only two affected hidden rows of a three-node
oriented face. The off-diagonal grid inner product is -1/2. -/
def rowChange (i k : Fin 3) (ri rk h g : ℝ) :=
  v i*((g^2-h^2)*ri/3-(g-h)*rk/6)-v k*(g-h)*ri/6

theorem primitive_pointwise (i k : Fin 3) (d : Bool) (ri rk h g xdot pdot : ℝ)
    (dx : xdot=sg d*(rk/6-g*ri/3)) (dp : pdot=g*xdot) :
    rowChange i k ri rk h g =
      -v i*sg d*(pdot-h*(sg d*(rk/6-h*ri/3)))+
        v k*sg d/2*(xdot-sg d*(rk/6-h*ri/3)) := by
  subst pdot;subst xdot;cases d <;> simp [rowChange,sg] <;> ring


/-- Stability of each individual projected finite-horizon branch primitive
for an arbitrary sequence of interacting approximants at a fixed nonzero
mark. The error bound is a normal-velocity discrepancy. -/
theorem branch_convergence (i k : Fin 3) (ik : i≠k) (d : Bool) (h : ℝ)
    {X : ℕ → ℝ → ℝ} {Y : ℝ → ℝ} {E : ℕ → ℝ} {ζ M : ℝ}
    (hz : ζ≠0) (y0 : Y 0=ζ) (x0 : Tendsto (fun n => X n 0) atTop (𝓝 ζ))
    (x : ∀ n, Window (left k d) (right i k d) (X n) 0 T (E n))
    (y : Window (left k d) (right i k d) Y 0 T 0)
    (e : ∀ n,0≤E n) (he : Tendsto E atTop (𝓝 0))
    (bound : ∀ n t, t ∈ Icc 0 T → |X n t|≤M) :
    Tendsto (fun n => branch i k d h (X n)) atTop (𝓝 (branch i k d h Y)) := by
  have hT : 0≤T := (time_pos rate_orders.1).le
  have hw : ContDiff ℝ 1 W := by unfold W;fun_prop
  have lim (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun n => X n t) atTop (𝓝 (Y t)) := by
    exact regular_convergence ht.1 (by unfold left r modes; fun_prop) (by unfold right r modes; fun_prop)
      (y0 ▸ regular i k ik d hz ht.2) (fun n => (x n).restrict le_rfl ht.1 ht.2)
      (y.restrict le_rfl ht.1 ht.2) e he (by rwa [y0])
  have w (f : ℝ→ℝ) (hf : AbsolutelyContinuousOnInterval f 0 T) := weighted_eq f hf
  have pair := weighted_primitives hT hw.contDiffOn.absolutelyContinuousOnInterval
    (fun n => (x n).ac) y.ac bound lim
  have h1 : Tendsto (fun n => weighted (X n)) atTop (𝓝 (weighted Y)) := by
    simpa only [w _ y.ac,w _ (x _).ac] using pair.1
  have h2 : Tendsto (fun n => weighted (fun t => max (X n t) 0)) atTop
      (𝓝 (weighted (fun t => max (Y t) 0))) := by
    simpa only [w _ (CircleReLUFaceStability.pos_ac y.ac),w _ (CircleReLUFaceStability.pos_ac (x _).ac)] using pair.2
  unfold branch
  exact ((h2.sub_const _).const_mul _).add ((h1.sub_const _).const_mul _)

end CircleFiniteWidth.ReLUPreReleaseFaces
