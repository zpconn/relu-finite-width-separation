module
public import CircleSharpTracking
public import Mathlib

/-! Static response of a coercive empirical Gram operator. Corrections use both
the row and the Gram from the same initialization. -/
public section
noncomputable section
open MeasureTheory Set Filter
namespace CircleSmoothStatic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
abbrev Op (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V
abbrev Row (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

def Coercive (k : ℝ) (A : Op V) := ∀ x, k*‖x‖^2 ≤ inner ℝ x (A x)

theorem Coercive.invertible {k : ℝ} {A : Op V} (hA : Coercive k A) (hk : 0<k) : A.IsInvertible := by
  have unit := A.isUnit_of_forall_le_norm_inner_map (c:=⟨k,hk.le⟩) hk (fun x => by
    rw [real_inner_comm,Real.norm_eq_abs]
    exact (mul_comm _ _).le.trans ((hA x).trans (le_abs_self _)))
  have bij := A.isUnit_iff_bijective.mp unit
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2),rfl⟩

theorem Coercive.inverse_bound {k : ℝ} {A : Op V} (hA : Coercive k A) (hk : 0<k) :
    ‖A.inverse‖ ≤ 1/k := by
  apply A.inverse.opNorm_le_bound (div_nonneg zero_le_one hk.le)
  intro y
  have hx : y=A (A.inverse y) := (hA.invertible hk).inverse_apply_eq.mp rfl
  have h := (hA (A.inverse y)).trans (real_inner_le_norm _ _)
  rw [←hx] at h
  by_cases hz : A.inverse y=0
  · simp [hz]; positivity
  have hp := norm_pos_iff.mpr hz
  have z : k*‖A.inverse y‖ ≤ ‖y‖ := by
    by_contra! bad
    nlinarith only [h,mul_pos hp (sub_pos.mpr bad)]
  rw [one_div_mul_eq_div,le_div_iff₀ hk]; linarith

omit [CompleteSpace V] in
theorem coercive_of_close {k d : ℝ} {A B : Op V} (hA : Coercive k A) (h : ‖B-A‖≤d) :
    Coercive (k-d) B := by
  intro x
  have := (abs_le.mp ((abs_real_inner_le_norm x ((B-A) x)).trans
    (mul_le_mul_of_nonneg_left (((B-A).le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))) (norm_nonneg x)))).1
  simp only [sub_apply,inner_sub_right] at this
  nlinarith [hA x]

/-- The centered first-order response of the infinite-time static readout,
as a real continuous linear functional of (Gram perturbation,row perturbation). -/
def steadyLinear (A : Op V) (q : Row V) (y : V) : (Op V × Row V) →L[ℝ] ℝ :=
  let x := A.inverse y
  ((ContinuousLinearMap.apply ℝ ℝ x).comp (ContinuousLinearMap.snd ℝ (Op V) (Row V))) -
    (((q.comp A.inverse).comp (ContinuousLinearMap.apply ℝ V x)).comp (ContinuousLinearMap.fst ℝ (Op V) (Row V)))

omit [CompleteSpace V] in
theorem steady_resolvent_identity {A B : Op V} (hA : A.IsInvertible) (hB : B.IsInvertible) (y : V) :
    B.inverse y - A.inverse y = -A.inverse ((B-A) (B.inverse y)) := by
  have h₁ := hA.inverse_apply_eq.mpr (rfl : A (B.inverse y) = A (B.inverse y))
  have h₂ : B (B.inverse y)=y := (hB.inverse_apply_eq.mp rfl).symm
  rw [sub_apply,h₂,map_sub,h₁]
  abel

omit [CompleteSpace V] in
theorem steady_taylor_identity {A B : Op V} (hA : A.IsInvertible) (hB : B.IsInvertible)
    (q p : Row V) (y : V) :
    p (B.inverse y) - q (A.inverse y) - steadyLinear A q y (B-A,p-q) =
      q (A.inverse ((B-A) (A.inverse ((B-A) (B.inverse y))))) -
      (p-q) (A.inverse ((B-A) (B.inverse y))) := by
  have e := steady_resolvent_identity hA hB y
  have hlin := congrArg (fun z => q (A.inverse ((B-A) z))) e
  simp only [map_sub,map_neg] at hlin
  have hp := congrArg (fun z => p z - q z) e
  simp only [map_sub,map_neg] at hp
  have hq := congrArg (fun v => q v) e
  simp only [map_sub,map_neg] at hq
  change p (B.inverse y)-q (A.inverse y)-((p (A.inverse y)-q (A.inverse y))-q (A.inverse ((B-A) (A.inverse y)))) = _
  rw [show (p-q) (A.inverse ((B-A) (B.inverse y))) = p (A.inverse ((B-A) (B.inverse y)))-q (A.inverse ((B-A) (B.inverse y))) by rfl]
  linarith

/-- Uniform endpoint Taylor remainder with the two quadratic contributions
kept separate. No relation between the row and Gram errors is required. -/
theorem steady_taylor_bound {k : ℝ} (hk : 0<k) {A B : Op V} (hA : Coercive k A) (hB : Coercive k B)
    (q p : Row V) (y : V) :
    |p (B.inverse y) - q (A.inverse y) - steadyLinear A q y (B-A,p-q)| ≤
      (‖q‖*(1/k)^3*‖B-A‖^2 + ‖p-q‖*(1/k)^2*‖B-A‖)*‖y‖ := by
  rw [steady_taylor_identity (hA.invertible hk) (hB.invertible hk)]
  have bound {T : Op V} (ht : Coercive k T) (x : V) : ‖T.inverse x‖ ≤ (1/k)*‖x‖ :=
    (T.inverse.le_opNorm x).trans (mul_le_mul_of_nonneg_right (ht.inverse_bound hk) (norm_nonneg x))
  have e := ((B-A).le_opNorm (B.inverse y)).trans (mul_le_mul_of_nonneg_left (bound hB y) (norm_nonneg _))
  have v := (bound hA ((B-A) (B.inverse y))).trans (mul_le_mul_of_nonneg_left e (by positivity))
  have w := ((B-A).le_opNorm _).trans (mul_le_mul_of_nonneg_left v (norm_nonneg _))
  have z := (bound hA _).trans (mul_le_mul_of_nonneg_left w (by positivity))
  have qB := (q.le_opNorm _).trans (mul_le_mul_of_nonneg_left z (norm_nonneg _))
  have pB := ((p-q).le_opNorm _).trans (mul_le_mul_of_nonneg_left v (norm_nonneg _))
  rw [Real.norm_eq_abs] at qB pB
  exact (abs_sub _ _).trans ((add_le_add qB pB).trans_eq (by ring))

section ProductLaw
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- The random initialization consists of L independent draws. For mirrored
initialization there are m=2L neurons with exactly L independent pairs. -/
abbrev draws (L : ℕ) := Measure.pi (fun _ : Fin L => ν)

def empirical {L : ℕ} (atom : Ω → E) (z : Fin L → Ω) := (L:ℝ)⁻¹ • ∑ i, atom (z i)

omit [CompleteSpace E] in
theorem empirical_integrable {L : ℕ} {atom : Ω → E} (hi : Integrable atom ν) :
    Integrable (empirical (L:=L) atom) (draws ν L) := by
  exact (integrable_finsetSum Finset.univ (fun i _ => (measurePreserving_eval _ i).integrable_comp_of_integrable hi)).smul _

omit [CompleteSpace E] in
theorem empirical_mean {L : ℕ} (hL : 0<L) {atom : Ω → E} (hi : Integrable atom ν) :
    (∫ z, empirical (L:=L) atom z ∂draws ν L) = ∫ ω, atom ω ∂ν := by
  have integr (i : Fin L) : Integrable (fun z : Fin L → Ω => atom (z i)) (draws ν L) :=
    (measurePreserving_eval _ i).integrable_comp_of_integrable hi
  have one (i : Fin L) : (∫ z : Fin L → Ω, atom (z i) ∂draws ν L) = ∫ ω, atom ω ∂ν := by
    have m := measurePreserving_eval (fun _ : Fin L => ν) i
    have hm := hi.aestronglyMeasurable
    rw [←m.map_eq] at hm
    exact (integral_map m.measurable.aemeasurable hm).symm.trans (congrArg (fun μ => ∫ x, atom x ∂μ) m.map_eq)
  unfold empirical
  rw [integral_smul,integral_finsetSum _ (fun i _ => integr i)]
  simp [one,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,show (L:ℝ)≠0 by exact_mod_cast hL.ne']

/-- Centering of a population linear response holds on the unrestricted
product law, with dependence between the row and Gram of each draw allowed. -/
theorem empirical_centered {L : ℕ} (hL : 0<L) (D : E →L[ℝ] ℝ) {atom : Ω → E}
    (hi : Integrable atom ν) :
    (∫ z, D (empirical (L:=L) atom z - ∫ ω, atom ω ∂ν) ∂draws ν L) = 0 := by
  have hm : Integrable (fun z : Fin L → Ω => empirical atom z - ∫ ω, atom ω ∂ν) (draws ν L) := (empirical_integrable (L:=L) ν hi).sub (integrable_const (∫ ω, atom ω ∂ν))
  rw [D.integral_comp_comm hm,integral_sub (empirical_integrable ν hi) (integrable_const _),empirical_mean ν hL hi]
  simp

/-- The first-order mean on a measurable good event is exactly the negative
mean lost on its complement. In particular conditioning may introduce a bias. -/
theorem good_event_centering {L : ℕ} (hL : 0<L) (D : E →L[ℝ] ℝ) {atom : Ω → E}
    (hi : Integrable atom ν) {G : Set (Fin L → Ω)} (hG : MeasurableSet G) :
    (∫ z in G, D (empirical atom z - ∫ ω, atom ω ∂ν) ∂draws ν L) =
      -(∫ z in Gᶜ, D (empirical atom z - ∫ ω, atom ω ∂ν) ∂draws ν L) := by
  have h := D.integrable_comp ((empirical_integrable (L:=L) ν hi).sub (integrable_const (∫ ω, atom ω ∂ν)))
  have e := integral_add_compl hG h
  change (∫ z in G, D (empirical atom z - ∫ ω, atom ω ∂ν) ∂draws ν L) +
    (∫ z in Gᶜ, D (empirical atom z - ∫ ω, atom ω ∂ν) ∂draws ν L) =
    ∫ z, D (empirical atom z - ∫ ω, atom ω ∂ν) ∂draws ν L at e
  rw [empirical_centered ν hL D hi] at e
  linarith

end ProductLaw
/-! The finite-time calculation uses a single autonomous linear flow on an
augmented space. Its second component stores the complete first variation
as a linear map of the empirical Gram perturbation. -/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 512

abbrev Sens (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := Op V →L[ℝ] V
abbrev Aug (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V × Sens V

def generator (A : Op V) : Op (Aug V) :=
  let X := ContinuousLinearMap.fst ℝ V (Sens V)
  let Z := ContinuousLinearMap.snd ℝ V (Sens V)
  (-(A.comp X)).prod (-((ContinuousLinearMap.compL ℝ (Op V) V V A).comp Z) -
    (ContinuousLinearMap.apply ℝ V).comp X)

def augmented (A : Op V) (y : V) (t : ℝ) : Aug V :=
  NormedSpace.exp (t • generator A) (y,0)

def residual (A : Op V) (y : V) (t : ℝ) := (augmented A y t).1
def response (A : Op V) (y : V) (t : ℝ) := (augmented A y t).2

private theorem augmented_deriv (A : Op V) (y : V) (t : ℝ) :
    HasDerivAt (augmented A y) (generator A (augmented A y t)) t :=
  (ContinuousLinearMap.apply ℝ (Aug V) (y,(0 : Sens V))).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (generator A) t)

theorem residual_deriv (A : Op V) (y : V) (t : ℝ) :
    HasDerivAt (residual A y) (-(A (residual A y t))) t :=
  (ContinuousLinearMap.fst ℝ V (Sens V)).hasFDerivAt.comp_hasDerivAt t (augmented_deriv A y t)

theorem response_deriv (A H : Op V) (y : V) (t : ℝ) :
    HasDerivAt (fun s => response A y s H)
      (-(A (response A y t H)) - H (residual A y t)) t :=
  ((ContinuousLinearMap.apply ℝ V H).comp (ContinuousLinearMap.snd ℝ V (Sens V))).hasFDerivAt.comp_hasDerivAt
    t (augmented_deriv A y t)

omit [CompleteSpace V] in
@[simp] theorem residual_zero (A : Op V) (y : V) : residual A y 0=y := by
  simp [residual,augmented]
omit [CompleteSpace V] in
@[simp] theorem response_zero (A : Op V) (y : V) : response A y 0=0 := by
  simp [response,augmented]

private theorem aug_contDiff (A : Op V) (y : V) : ContDiff ℝ 1 (augmented A y) := by
  have h := augmented_deriv A y
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (h t).differentiableAt,?_⟩
  have he : deriv (augmented A y) = fun t => generator A (augmented A y t) := funext (fun t => (h t).deriv)
  rw [he]
  exact (generator A).continuous.comp (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt)

theorem residual_contDiff (A : Op V) (y : V) : ContDiff ℝ 1 (residual A y) :=
  (ContinuousLinearMap.fst ℝ V (Sens V)).contDiff.comp (aug_contDiff A y)

theorem response_contDiff (A : Op V) (y : V) : ContDiff ℝ 1 (response A y) :=
  (ContinuousLinearMap.snd ℝ V (Sens V)).contDiff.comp (aug_contDiff A y)

/-- The finite-horizon population readout predicted by a static row and Gram. -/
def staticAt (A : Op V) (q : Row V) (y : V) (T : ℝ) :=
  ∫ t in (0:ℝ)..T, q (residual A y t)

/-- The first derivative includes the row response and the integrated Gram
variation. As at infinite time it is a deterministic continuous linear functional. -/
def timeLinear (A : Op V) (q : Row V) (y : V) (T : ℝ) : (Op V × Row V) →L[ℝ] ℝ :=
  ∫ t in (0:ℝ)..T, (q.comp (response A y t)).comp (ContinuousLinearMap.fst ℝ (Op V) (Row V)) +
    (ContinuousLinearMap.apply ℝ ℝ (residual A y t)).comp (ContinuousLinearMap.snd ℝ (Op V) (Row V))

theorem timeLinear_apply (A H : Op V) (q e : Row V) (y : V) (T : ℝ) :
    timeLinear A q y T (H,e) = ∫ t in (0:ℝ)..T, q (response A y t H) + e (residual A y t) := by
  let L (t : ℝ) := (q.comp (response A y t)).comp (ContinuousLinearMap.fst ℝ (Op V) (Row V)) +
    (ContinuousLinearMap.apply ℝ ℝ (residual A y t)).comp (ContinuousLinearMap.snd ℝ (Op V) (Row V))
  have hc : Continuous L := by
    have h1 := (response_contDiff A y).continuous
    have h2 := (residual_contDiff A y).continuous
    unfold L;fun_prop
  exact ((ContinuousLinearMap.apply ℝ ℝ (H,e)).intervalIntegral_comp_comm (hc.intervalIntegrable 0 T)).symm

private def area (r : ℝ → V) (T : ℝ) := ∫ s in (0:ℝ)..T, ‖r s‖

omit [CompleteSpace V] in
/-- An L¹-in-time input-output inequality. The right side applies also to a
forcing correlated with the operator of the evolving trajectory. -/
private theorem forcing_area {A : Op V} {r f : ℝ → V} {T k : ℝ} (hA : Coercive k A)
    (hk : 0<k) (hT : 0≤T) (cr : ContDiff ℝ 1 r) (cf : Continuous f)
    (ode : ∀ t, HasDerivAt r (-(A (r t))+f t) t) :
    area r T ≤ (‖r 0‖+area f T)/k := by
  have b := CircleSharpTracking.integrated_response r (fun s => ‖f s‖) (k:=k) hT
    (lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval cr.contDiffOn.absolutelyContinuousOnInterval)
    (cf.norm.intervalIntegrable 0 T) (ae_of_all _ fun s _ => by
      refine ⟨norm_nonneg _,_,ode s,?_⟩
      rw [inner_add_right,inner_neg_right]
      linarith [hA (r s),real_inner_le_norm (r s) (f s)])
  apply (le_div_iff₀ hk).mpr
  unfold area at *
  linarith [norm_nonneg (r T)]

omit [CompleteSpace V] in
private theorem apply_area {H : Op V} {r : ℝ → V} (cr : Continuous r) {T : ℝ} (hT : 0≤T) :
    area (fun t => -H (r t)) T ≤ ‖H‖*area r T := by
  unfold area
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hT ((H.continuous.comp cr).neg.norm.intervalIntegrable 0 T)
    ((cr.norm.const_mul ‖H‖).intervalIntegrable 0 T)
  intro t _
  change ‖-(H (r t))‖ ≤ _
  simpa only [norm_neg] using H.le_opNorm (r t)

private theorem residual_area {A : Op V} {T k : ℝ} (hA : Coercive k A) (hk : 0<k) (hT : 0≤T) (y : V) :
    area (residual A y) T ≤ (1/k)*‖y‖ := by
  have b := forcing_area (A:=A) (r:=residual A y) (f:=fun _ => 0) hA hk hT
    (residual_contDiff A y) continuous_const (fun t => by simpa using residual_deriv A y t)
  simpa [area,div_eq_inv_mul] using b

omit [CompleteSpace V] in
private theorem forced_area {A H : Op V} {r f : ℝ → V} {T k : ℝ} (hA : Coercive k A)
    (hk : 0<k) (hT : 0≤T) (cr : ContDiff ℝ 1 r) (cf : Continuous f) (z : r 0=0)
    (ode : ∀ t, HasDerivAt r (-(A (r t)) - H (f t)) t) :
    area r T ≤ ((1/k)*‖H‖)*area f T := by
  have b := forcing_area (f:=fun t => -H (f t)) hA hk hT cr (H.continuous.comp cf).neg (fun t => by simpa only [sub_eq_add_neg] using ode t)
  rw [z,norm_zero,zero_add] at b
  calc
    _ ≤ _ := b
    _ ≤ ‖H‖*area f T / k := div_le_div_of_nonneg_right (apply_area cf hT) hk.le
    _ = _ := by ring

private theorem first_area {A : Op V} {T k : ℝ} (hA : Coercive k A) (hk : 0<k) (hT : 0≤T) (H : Op V) (y : V) :
    area (fun t => response A y t H) T ≤ ((1/k)^2*‖H‖)*‖y‖ := by
  have cr := (ContinuousLinearMap.apply ℝ V H).contDiff.comp (response_contDiff A y)
  have b := forced_area hA hk hT cr (residual_contDiff A y).continuous (by simp)
    (response_deriv A H y)
  exact b.trans ((mul_le_mul_of_nonneg_left (residual_area hA hk hT y) (by positivity)).trans_eq (by ring))

private theorem integral_force_error {A B : Op V} {T k : ℝ} (hA : Coercive k A) (hB : Coercive k B)
    (hk : 0<k) (hT : 0≤T) (y : V) :
    let e := fun t => residual B y t - residual A y t
    let w := fun t => e t - response A y t (B-A)
    area e T ≤ (1/k)^2*‖B-A‖*‖y‖ ∧ area w T ≤ (1/k)^3*‖B-A‖^2*‖y‖ := by
  let e := fun t => residual B y t-residual A y t
  let w := fun t => e t-response A y t (B-A)
  have ec : ContDiff ℝ 1 e := (residual_contDiff B y).sub (residual_contDiff A y)
  have wc : ContDiff ℝ 1 w := ec.sub ((ContinuousLinearMap.apply ℝ V (B-A)).contDiff.comp (response_contDiff A y))
  have ed (t : ℝ) : HasDerivAt e (-A (e t)-(B-A) (residual B y t)) t := by
    convert (residual_deriv B y t).sub (residual_deriv A y t) using 1
    simp only [e,map_sub,sub_apply];abel
  have wd (t : ℝ) : HasDerivAt w (-A (w t)-(B-A) (e t)) t := by
    convert (ed t).sub (response_deriv A (B-A) y t) using 1
    simp only [w,e,map_sub,sub_apply];abel
  have e₁ := forced_area hA hk hT ec (residual_contDiff B y).continuous (by simp [e]) ed
  have e₂ := e₁.trans (mul_le_mul_of_nonneg_left (residual_area hB hk hT y) (by positivity))
  have w₁ := forced_area hA hk hT wc ec.continuous (by simp [w,e]) wd
  have w₂ := w₁.trans (mul_le_mul_of_nonneg_left e₂ (by positivity))
  exact ⟨e₂.trans_eq (by ring),w₂.trans_eq (by ring)⟩

omit [CompleteSpace V] in
private theorem row_area (q : Row V) {r : ℝ → V} (hr : Continuous r) {T : ℝ} (ht : 0≤T) :
    |∫ t in (0:ℝ)..T, q (r t)| ≤ ‖q‖*area r T := by
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  unfold area
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht ((q.continuous.comp hr).abs.intervalIntegrable 0 T)
    ((hr.norm.const_mul _).intervalIntegrable 0 T)
  intro s _
  exact q.le_opNorm _

theorem timeLinear_bound {A : Op V} {T k : ℝ} (hA : Coercive k A) (hk : 0<k) (hT : 0≤T)
    (q e : Row V) (H : Op V) (y : V) :
    |timeLinear A q y T (H,e)| ≤ (‖q‖*(1/k)^2*‖H‖+‖e‖*(1/k))*‖y‖ := by
  have r := (residual_contDiff A y).continuous
  have d : Continuous (fun s => response A y s H) :=
    (ContinuousLinearMap.apply ℝ V H).continuous.comp (response_contDiff A y).continuous
  rw [timeLinear_apply,intervalIntegral.integral_add (f:=fun t => q (response A y t H)) (g:=fun t => e (residual A y t)) ((q.continuous.comp d).intervalIntegrable 0 T)
    ((e.continuous.comp r).intervalIntegrable 0 T)]
  exact (abs_add_le _ _).trans ((add_le_add
    ((row_area q d hT).trans (mul_le_mul_of_nonneg_left (first_area hA hk hT H y) (norm_nonneg q)))
    ((row_area e r hT).trans (mul_le_mul_of_nonneg_left (residual_area hA hk hT y) (norm_nonneg e)))).trans_eq (by ring))

/-- Finite-time static Taylor estimate, with the same quadratic majorant as
the endpoint. Its constant is independent of the horizon and of the draw. -/
theorem finite_taylor_bound {A B : Op V} {T k : ℝ} (hA : Coercive k A) (hB : Coercive k B)
    (hk : 0<k) (hT : 0≤T) (q p : Row V) (y : V) :
    |staticAt B p y T-staticAt A q y T-timeLinear A q y T (B-A,p-q)| ≤
      (‖q‖*(1/k)^3*‖B-A‖^2+‖p-q‖*(1/k)^2*‖B-A‖)*‖y‖ := by
  let e := fun t => residual B y t-residual A y t
  let w := fun t => e t-response A y t (B-A)
  have ar := (residual_contDiff A y).continuous
  have br := (residual_contDiff B y).continuous
  have VAR : Continuous (fun t => response A y t (B-A)) :=
    (ContinuousLinearMap.apply ℝ V (B-A)).continuous.comp (response_contDiff A y).continuous
  have ec : Continuous e := br.sub ar
  have wc : Continuous w := ec.sub VAR
  have id : staticAt B p y T-staticAt A q y T-timeLinear A q y T (B-A,p-q) =
      (∫ t in (0:ℝ)..T, q (w t)) + ∫ t in (0:ℝ)..T, (p-q) (e t) := by
    unfold staticAt
    rw [timeLinear_apply,←intervalIntegral.integral_sub (f:=fun t => p (residual B y t)) (g:=fun t => q (residual A y t)) ((p.continuous.comp br).intervalIntegrable 0 T)
      ((q.continuous.comp ar).intervalIntegrable 0 T)]
    have h1 : Continuous (fun t => p (residual B y t) - q (residual A y t)) := (p.continuous.comp br).sub (q.continuous.comp ar)
    have h2 : Continuous (fun t => q (response A y t (B-A))+(p-q) (residual A y t)) :=
      (q.continuous.comp VAR).add ((p-q).continuous.comp ar)
    rw [←intervalIntegral.integral_sub (h1.intervalIntegrable 0 T) (h2.intervalIntegrable 0 T),
      ←intervalIntegral.integral_add (f:=fun t => q (w t)) (g:=fun t => (p-q) (e t)) ((q.continuous.comp wc).intervalIntegrable 0 T) (((p-q).continuous.comp ec).intervalIntegrable 0 T)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [w,e,sub_apply,map_sub]
    ring
  rcases integral_force_error hA hB hk hT y with ⟨E,W⟩
  rw [id]
  exact (abs_add_le _ _).trans ((add_le_add
    ((row_area q wc hT).trans (mul_le_mul_of_nonneg_left W (norm_nonneg q)))
    ((row_area (p-q) ec hT).trans (mul_le_mul_of_nonneg_left E (norm_nonneg _)))).trans_eq (by ring))

section Fluctuations
open ProbabilityTheory
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

omit [CompleteSpace E] in
theorem empirical_L2 {L : ℕ} {atom : Ω → E} (hi : MemLp atom 2 ν) :
    MemLp (empirical (L:=L) atom) 2 (draws ν L) := by
  exact (memLp_finsetSum Finset.univ (fun i _ => hi.comp_measurePreserving (measurePreserving_eval _ i))).const_smul _

private theorem scalar_variance {L : ℕ} (hL : 0<L) {f : Ω → ℝ} (hf : MemLp f 2 ν) :
    (∫ z, (empirical (L:=L) f z-∫ x, f x ∂ν)^2 ∂draws ν L) = variance f ν / L := by
  have e := variance_eq_integral (empirical_L2 (L:=L) ν hf).aemeasurable
  rw [empirical_mean ν hL (hf.integrable (by norm_num))] at e
  let S := ∑ i : Fin L, fun z : Fin L → Ω => f (z i)
  have hs := variance_sum_pi (ι:=Fin L) (μ:=fun _ => ν) (X:=fun _ => f) (fun _ => hf)
  change variance S (draws ν L) = _ at hs
  have data : empirical (L:=L) f = fun z => (L:ℝ)⁻¹*S z := by
    ext z
    simp [empirical,S,Finset.sum_apply,smul_eq_mul]
  rw [←e,data,variance_const_mul,hs]
  have hn : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
  simp [Finset.sum_const,Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- A fixed finite-dimensional operator-valued statistic of genuinely independent
draws has an inverse-sample-size bound in its native norm. The one-draw variance of
each scalar coordinate is computed before summing across coordinates. -/
theorem empirical_square [FiniteDimensional ℝ E] {atom : Ω → E} (hi : MemLp atom 2 ν) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℕ, 0<L →
    (∫ z, ‖empirical (L:=L) atom z-∫ x, atom x ∂ν‖^2 ∂draws ν L) ≤ C/L := by
  let n := Module.finrank ℝ E
  let J : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let coord (i : Fin n) : E →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (J : E →L[ℝ] _)
  let K := ‖(J.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] E)‖^2
  refine ⟨K*∑ i, variance (fun x => coord i (atom x)) ν,mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => variance_nonneg _ _),?_⟩
  intro L hL
  let d (z : Fin L → Ω) := empirical atom z - ∫ x, atom x ∂ν
  have hd : MemLp d 2 (draws ν L) := (empirical_L2 ν hi).sub (memLp_const _)
  have hj (i : Fin n) : MemLp (fun z => coord i (d z)) 2 (draws ν L) := hd.continuousLinearMap_comp (coord i)
  have integr (i : Fin n) : (∫ z, (coord i (d z))^2 ∂draws ν L) = variance (fun x => coord i (atom x)) ν / L := by
    have e (z : Fin L → Ω) : coord i (d z) =
        empirical (fun x => coord i (atom x)) z - ∫ x, coord i (atom x) ∂ν := by
      rw [(coord i).integral_comp_comm (hi.integrable (by norm_num))]
      simp only [d,empirical,map_sub,map_smul,map_sum]
    simp_rw [e]
    exact scalar_variance ν hL (hi.continuousLinearMap_comp (coord i))
  have jt : Integrable (fun z => ∑ i, (coord i (d z))^2) (draws ν L) :=
    integrable_finsetSum _ fun i _ => (hj i).integrable_sq
  have dom (z : Fin L → Ω) : ‖d z‖^2 ≤ K*∑ i, (coord i (d z))^2 := by
    have le := (J.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] E).le_opNorm (J (d z))
    rw [ContinuousLinearEquiv.coe_coe,J.symm_apply_apply] at le
    have p := pow_le_pow_left₀ (norm_nonneg _) le 2
    rw [mul_pow,EuclideanSpace.real_norm_sq_eq] at p
    exact p
  change (∫ z, ‖d z‖^2 ∂draws ν L) ≤ _
  calc
    _ ≤ _ := integral_mono (hd.norm.integrable_sq) (jt.const_mul K) dom
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hj i).integrable_sq)]
      simp_rw [integr]
      rw [←Finset.sum_div]
      ring

end Fluctuations
/-- A finite observation time, or the interpolating static endpoint. -/
def observable (y : V) (t : Option ℝ) (x : Op V × Row V) : ℝ := match t with
  | none => x.2 (x.1.inverse y)
  | some T => staticAt x.1 x.2 y T

def variation (y : V) (t : Option ℝ) (x : Op V × Row V) : (Op V × Row V) →L[ℝ] ℝ := match t with
  | none => steadyLinear x.1 x.2 y
  | some T => timeLinear x.1 x.2 y T

def admissible : Option ℝ → Prop
  | none => True
  | some T => 0≤T

private theorem steadyLinear_bound {A : Op V} {k : ℝ} (hA : Coercive k A) (hk : 0<k)
    (q e : Row V) (H : Op V) (y : V) :
    |steadyLinear A q y (H,e)| ≤ (‖q‖*(1/k)^2*‖H‖+‖e‖*(1/k))*‖y‖ := by
  have b (x : V) : ‖A.inverse x‖ ≤ (1/k)*‖x‖ :=
    (A.inverse.le_opNorm x).trans (mul_le_mul_of_nonneg_right (hA.inverse_bound hk) (norm_nonneg x))
  have eh := (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b y) (norm_nonneg _))
  have yH := (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b y) (norm_nonneg _))
  have qh := (q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((b _).trans (mul_le_mul_of_nonneg_left yH (by positivity))) (norm_nonneg _))
  change |e (A.inverse y)-q (A.inverse (H (A.inverse y)))|≤_
  exact (abs_sub _ _).trans ((add_le_add eh qh).trans_eq (by ring))

/-- Operator-norm bound uniform across finite horizons and the endpoint. -/
theorem variation_bound {x : Op V × Row V} {k : ℝ} (hk : 0<k) (hx : Coercive k x.1) (y : V)
    {t : Option ℝ} (ht : admissible t) :
    ‖variation y t x‖ ≤ (‖x.2‖*(1/k)^2+1/k)*‖y‖ := by
  apply (variation y t x).opNorm_le_bound (by positivity)
  intro d
  have h : |variation y t x d| ≤ (‖x.2‖*(1/k)^2*‖d.1‖+‖d.2‖*(1/k))*‖y‖ := by
    cases t with
    | none => exact steadyLinear_bound hx hk _ _ _ _
    | some T => exact timeLinear_bound hx hk ht _ _ _ _
  calc
    _ ≤ _ := h
    _ ≤ (‖x.2‖*(1/k)^2*‖d‖+‖d‖*(1/k))*‖y‖ := by
      gcongr <;> first | exact norm_fst_le _ | exact norm_snd_le _
    _ = _ := by ring

theorem observable_taylor_bound {x z : Op V × Row V} {k : ℝ} (hk : 0<k)
    (hx : Coercive k x.1) (hz : Coercive k z.1) (y : V) {t : Option ℝ} (ht : admissible t) :
    |observable y t z-observable y t x-variation y t x (z-x)| ≤
      (‖x.2‖*(1/k)^3+(1/k)^2)*‖y‖*‖z-x‖^2 := by
  have h : |observable y t z-observable y t x-variation y t x (z-x)| ≤
      (‖x.2‖*(1/k)^3*‖z.1-x.1‖^2+‖z.2-x.2‖*(1/k)^2*‖z.1-x.1‖)*‖y‖ := by
    cases t with
    | none => exact steady_taylor_bound hk hx hz _ _ _
    | some T => exact finite_taylor_bound hx hz hk ht _ _ _
  have f : ‖z.1-x.1‖≤‖z-x‖ := norm_fst_le (z-x)
  have s : ‖z.2-x.2‖≤‖z-x‖ := norm_snd_le (z-x)
  calc
    _ ≤ _ := h
    _ ≤ (‖x.2‖*(1/k)^3*‖z-x‖^2+‖z-x‖*(1/k)^2*‖z-x‖)*‖y‖ := by gcongr
    _ = _ := by ring

theorem staticAt_continuous (y : V) (T : ℝ) : Continuous (fun x : Op V × Row V => staticAt x.1 x.2 y T) := by
  unfold staticAt
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun x : (Op V × Row V) × ℝ => x.1.2 ((NormedSpace.exp (x.2 • generator x.1.1) (y,(0 : Sens V))).1))
  have hg : Continuous (fun a : Op V => generator a) := by
    let X := ContinuousLinearMap.fst ℝ V (Sens V)
    let Z := ContinuousLinearMap.snd ℝ V (Sens V)
    let P : ((Aug V →L[ℝ] V) × (Aug V →L[ℝ] Sens V)) ≃ₗᵢ[ℝ] (Op (Aug V)) :=
      ContinuousLinearMap.prodₗᵢ ℝ
    change Continuous (fun a : Op V => P (-(a.comp X),-((ContinuousLinearMap.compL ℝ (Op V) V V a).comp Z) - (ContinuousLinearMap.apply ℝ V).comp X))
    apply P.continuous.comp
    fun_prop
  have he : Continuous (NormedSpace.exp : Op (Aug V) → Op (Aug V)) :=
    continuous_iff_continuousAt.mpr fun z => (NormedSpace.exp_analytic (𝕂:=ℝ) z).continuousAt
  fun_prop

/-- Totalization by zero at singular operators is Borel. Observing a finite
time gives a continuous function on all pairs, including singular Grams. -/
theorem observable_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Op V × Row V} (hX : AEStronglyMeasurable X μ) (t : Option ℝ) (y : V) :
    AEStronglyMeasurable (fun z => observable y t (X z)) μ := by
  classical
  cases t with
  | some T => exact (staticAt_continuous y T).comp_aestronglyMeasurable hX
  | none =>
    borelize (Op V × Row V)
    let S := {x : Op V × Row V | x.1.IsInvertible}
    have op : IsOpen S := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage continuous_fst
    have hc : ContinuousOn (fun x : Op V × Row V => x.2 (x.1.inverse y)) S := by
      intro x hx
      have hA : x.1.IsInvertible := hx
      have h := (hA.contDiffAt_map_inverse (n:=1)).continuousAt.comp continuous_fst.continuousAt
      exact (continuous_snd.continuousAt.clm_apply (h.clm_apply continuousAt_const)).continuousWithinAt
    have eq : observable y none = S.piecewise (fun x => x.2 (x.1.inverse y)) (fun _ => 0) := by
      ext x
      by_cases h : x∈S
      · simp [observable,h]
      · have hn : ¬x.1.IsInvertible := h
        simp [observable,h,ContinuousLinearMap.inverse_of_not_isInvertible hn]
    rw [eq]
    exact ((hc.measurable_piecewise continuous_const.continuousOn op.measurableSet).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable

section ExpectedResponse
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

private theorem integrable_remainder {atom : Ω → Op V × Row V} (hAtom : MemLp atom 2 ν)
    {k : ℝ} (hk : 0<k) (hpop : Coercive k (∫ x, atom x ∂ν).1) (y : V)
    {L : ℕ} {G : Set (Fin L → Ω)} (hG : MeasurableSet G) (coerc : ∀ z∈G, Coercive k (empirical atom z).1)
    {t : Option ℝ} (ht : admissible t) :
    let x := ∫ ω, atom ω ∂ν
    IntegrableOn (fun z => observable y t (empirical atom z)-observable y t x -
      variation y t x (empirical atom z-x)) G (draws ν L) := by
  let x := ∫ ω, atom ω ∂ν
  let d := fun z : Fin L → Ω => empirical atom z - x
  let K := (‖x.2‖*(1/k)^3+(1/k)^2)*‖y‖
  have hd : MemLp d 2 (draws ν L) := (empirical_L2 ν hAtom).sub (memLp_const _)
  have hF := (observable_aemeasurable (empirical_L2 (L:=L) ν hAtom).aestronglyMeasurable t y).sub
    (aestronglyMeasurable_const (b:=observable y t x))
  have hl := (variation y t x).integrable_comp (hd.integrable (by norm_num))
  apply ((hd.norm.integrable_sq.const_mul K).restrict).mono' (hF.sub hl.aestronglyMeasurable).restrict
  exact ae_restrict_of_forall_mem hG (fun z hz => observable_taylor_bound hk hpop (coerc z hz) y ht)

/-- Absolute integrability of the actual signed static deviation on a coercive
event, with arbitrary finite time or the interpolating endpoint. -/
theorem integrable_static_on_good {atom : Ω → Op V × Row V} (hAtom : MemLp atom 2 ν)
    {k : ℝ} (hk : 0<k) (hpop : Coercive k (∫ x, atom x ∂ν).1) (y : V)
    {L : ℕ} {G : Set (Fin L → Ω)} (hG : MeasurableSet G) (coerc : ∀ z∈G, Coercive k (empirical atom z).1)
    {t : Option ℝ} (ht : admissible t) :
    IntegrableOn (fun z => observable y t (empirical atom z)-observable y t (∫ ω, atom ω ∂ν)) G (draws ν L) := by
  let x := ∫ ω, atom ω ∂ν
  let d := fun z : Fin L → Ω => empirical atom z - x
  have hd : MemLp d 2 (draws ν L) := (empirical_L2 ν hAtom).sub (memLp_const _)
  have hl := (variation y t x).integrable_comp (hd.integrable (by norm_num))
  have h := (integrable_remainder ν hAtom hk hpop y hG coerc ht).add hl.restrict
  exact h.congr (ae_of_all _ fun z => sub_add_cancel _ _)

/-- Signed mean on a measurable initialization event. The constant works
for all sample sizes, all admissible times, and every event at that size
satisfying the coercivity and discarded-mass conditions. -/
theorem expected_static_on_good [FiniteDimensional ℝ V]
    {atom : Ω → Op V × Row V} (hAtom : MemLp atom 2 ν)
    {k : ℝ} (hk : 0<k) (hpop : Coercive k (∫ x, atom x ∂ν).1) (y : V) (D : ℝ) (hD : 0≤D) :
    ∃ C : ℝ, 0≤C ∧ ∀ (L : ℕ) (_ : 0<L) (G : Set (Fin L → Ω)) (_ : MeasurableSet G),
      (draws ν L).real Gᶜ ≤ D/L →
      (∀ z∈G, Coercive k (empirical atom z).1) →
      ∀ t : Option ℝ, admissible t →
      |∫ z in G, observable y t (empirical atom z) - observable y t (∫ x, atom x ∂ν) ∂draws ν L| ≤ C/L := by
  let x := ∫ ω, atom ω ∂ν
  let B := (‖x.2‖*(1/k)^2+1/k)*‖y‖
  let K := (‖x.2‖*(1/k)^3+(1/k)^2)*‖y‖
  have bpos : 0≤B := by dsimp [B];positivity
  have kpos : 0≤K := by dsimp [K];positivity
  obtain ⟨M,hM,hv⟩ := empirical_square ν hAtom
  refine ⟨K*M+B*(M+D), by positivity,?_⟩
  intro L hL G hG miss coerc t ht
  let d := fun z : Fin L → Ω => empirical atom z - x
  let F := fun z : Fin L → Ω => observable y t (empirical atom z) - observable y t x
  let l := fun z : Fin L → Ω => variation y t x (d z)
  let R := fun z : Fin L → Ω => F z-l z
  let law := draws ν L
  have hd : MemLp d 2 law := (empirical_L2 ν hAtom).sub (memLp_const _)
  have hl : Integrable l law := (variation y t x).integrable_comp (hd.integrable (by norm_num))
  have rp (z) (hz : z∈G) : |R z| ≤ K*‖d z‖^2 := observable_taylor_bound hk hpop (coerc z hz) y ht
  have iR : IntegrableOn R G law := integrable_remainder ν hAtom hk hpop y hG coerc ht
  have l_bound (z) : |l z|≤B*(‖d z‖^2+1) := by
    have h := ((variation y t x).le_opNorm (d z)).trans (mul_le_mul_of_nonneg_right
      (variation_bound hk hpop y ht) (norm_nonneg _))
    exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖d z‖-1/2)]) bpos)
  have sq (E : Set (Fin L → Ω)) : (∫ z in E, ‖d z‖^2 ∂law) ≤ M/L :=
    (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun z => sq_nonneg _) hd.norm.integrable_sq).trans (hv L hL)
  have rem : |∫ z in G, R z ∂law| ≤ K*(M/L) := by
    apply (norm_integral_le_integral_norm (μ:=law.restrict G) R).trans
    have hh := integral_mono_ae iR.norm ((hd.norm.integrable_sq.const_mul K).restrict (s:=G))
      (ae_restrict_of_forall_mem hG rp)
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (sq G) kpos)
  have center : (∫ z in G, l z ∂law) = -(∫ z in Gᶜ, l z ∂law) :=
    good_event_centering ν hL _ (hAtom.integrable (by norm_num)) hG
  have lin : |∫ z in G, l z ∂law| ≤ B*(M/L + D/L) := by
    rw [center,abs_neg]
    apply (norm_integral_le_integral_norm (μ:=law.restrict Gᶜ) l).trans
    have h := integral_mono hl.restrict.norm (((hd.norm.integrable_sq.add (integrable_const (1:ℝ))).const_mul B).restrict (s:=Gᶜ)) l_bound
    change (∫ z in Gᶜ, ‖l z‖ ∂law) ≤ ∫ z in Gᶜ, B*(‖d z‖^2+1) ∂law at h
    rw [integral_const_mul,integral_add hd.norm.integrable_sq.restrict (integrable_const _)] at h
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using
      h.trans (mul_le_mul_of_nonneg_left (add_le_add (sq Gᶜ) (by simpa using miss)) bpos)
  have sum : (∫ z in G, F z ∂law) = (∫ z in G, R z ∂law)+(∫ z in G, l z ∂law) := by
    rw [←integral_add iR hl.restrict]
    apply integral_congr_ae (ae_of_all _ fun z => by change F z = (F z-l z)+l z;ring)
  change |∫ z in G, F z ∂law| ≤ _
  rw [sum]
  exact (abs_add_le _ _).trans ((add_le_add rem lin).trans_eq (by ring))

end ExpectedResponse
end CircleSmoothStatic
