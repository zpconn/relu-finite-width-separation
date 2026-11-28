module
public import ReLUResonanceProbability
import all ReLUResonance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Tactic

/-! Quantitative perturbation of the two three-node velocity zeros. All
derivative bounds are essential bounds; no differentiability at a selected
gate switch is required. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open CircleFiniteWidth.ReLUResonance
open scoped Topology
namespace CircleFiniteWidth.ReLUResonanceRoots

def velocity (a b t : ℝ) := a*exp (-a*t) - b/2*exp (-b*t)

theorem has_velocity (a b t : ℝ) : HasDerivAt (R a b) (velocity a b t) t := by
  have v (x : ℝ) := ((hasDerivAt_id t).const_mul (-x)).exp
  apply ((v a).neg.add ((v b).const_mul (1/2))).congr_deriv
  simp only [id_eq,mul_one,velocity];ring

/-- A fixed positive-slope neighborhood, whose endpoints lie strictly on
either side of the population root and at positive physical times. -/
theorem population_window {a b : ℝ} (hab : b<a) :
    ∃ d c : ℝ, 0<d ∧ 0<c ∧ 0<zeroTime a b-d ∧ ∀ t∈Icc (zeroTime a b-d) (zeroTime a b+d),
      c ≤ velocity a b t := by
  let T := zeroTime a b
  have ht : 0<T := time_pos hab
  have hh := (has_velocity a b T).unique (residual_deriv hab)
  have hD : 0<velocity a b T := by rw [hh];positivity
  let c := velocity a b T/2
  have hc : 0<c := by dsimp [c];positivity
  have cx : Continuous (velocity a b) := by unfold velocity;fun_prop
  have ev : ∀ᶠ t in 𝓝 T, c<velocity a b t :=
    (continuousAt_const (y:=c)).eventually_lt cx.continuousAt (by dsimp [c];linarith)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp ev
  let d := min T δ/2
  have hd : 0<d := by dsimp [d];positivity
  refine ⟨d,c,hd,hc,by dsimp [d];linarith [min_le_left T δ],?_⟩
  intro t hm
  apply (h ?_).le
  rw [Real.dist_eq,abs_lt]
  change T-d≤t ∧ t≤T+d at hm
  dsimp [d] at hm;constructor <;> linarith [min_le_right T δ,hm.1,hm.2]

private theorem restrict_ac {f : ℝ → ℝ} {A B x y : ℝ} (hAB : A≤B) (hxy : x≤y)
    (hx : A≤x) (hy : y≤B) (hf : AbsolutelyContinuousOnInterval f A B) : AbsolutelyContinuousOnInterval f x y :=
  hf.mono (by rw [uIcc_of_le hxy,uIcc_of_le hAB];exact Icc_subset_Icc hx hy)

private theorem mono_int {f g : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), f t≤g t) :
    (∫ t in a..b,f t) ≤ ∫ t in a..b,g t := by
  simp only [intervalIntegral.integral_of_le hab]
  exact integral_mono_ae hf.1 hg.1 h

/-- A lower a.e. slope on a closed interval controls every secant. -/
theorem slope_secant {f : ℝ → ℝ} {A B c : ℝ} (hAB : A≤B) (hf : AbsolutelyContinuousOnInterval f A B)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc A B), c≤deriv f t) {x y : ℝ}
    (hx : x∈Icc A B) (hy : y∈Icc A B) (hxy : x≤y) : c*(y-x) ≤ f y-f x := by
  have ac := restrict_ac hAB hxy hx.1 hy.2 hf
  have h := mono_int hxy (intervalIntegrable_const (c:=c))
    ac.intervalIntegrable_deriv (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hx.1 hy.2) le_rfl) hd)
  rw [intervalIntegral.integral_const,smul_eq_mul,ac.integral_deriv_eq_sub] at h
  linarith only [h]

theorem increment_abs {f : ℝ → ℝ} {A B d : ℝ} (hAB : A≤B) (hf : AbsolutelyContinuousOnInterval f A B)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc A B), |deriv f t|≤d) {x y : ℝ}
    (hx : x∈Icc A B) (hy : y∈Icc A B) : |f y-f x| ≤ d*|y-x| := by
  wlog hxy : x≤y generalizing x y
  · simpa only [abs_sub_comm (f x),abs_sub_comm x] using this hy hx (le_of_not_ge hxy)
  have low := slope_secant hAB hf (hd.mono fun t h => (abs_le.mp h).1) hx hy hxy
  have ac := restrict_ac hAB hxy hx.1 hy.2 hf
  have up := mono_int hxy ac.intervalIntegrable_deriv
    (intervalIntegrable_const (c:=d))
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hx.1 hy.2) le_rfl) (hd.mono fun t h => (abs_le.mp h).2))
  rw [intervalIntegral.integral_const,smul_eq_mul,ac.integral_deriv_eq_sub] at up
  rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_le];exact ⟨by linarith only [low],by linarith only [up]⟩

/-- Root existence, uniqueness and location, applied to the actual continuous
residual combinations A=r_l and B=2r_i-r_l on the tracking event. -/
theorem stable_zero {f : ℝ → ℝ} {T d c e : ℝ} (hd : 0<d) (hc : 0<c)
    (hsmall : e < c*d) (hf : AbsolutelyContinuousOnInterval f (T-d) (T+d))
    (hslope : ∀ᵐ t ∂volume.restrict (Ioc (T-d) (T+d)), c≤deriv f t)
    (herr : |f T|≤e) : StrictMonoOn f (Icc (T-d) (T+d)) ∧
    ∃ p∈Icc (T-d) (T+d), f p=0 ∧ |p-T|≤e/c ∧
      ∀ q∈Icc (T-d) (T+d), f q=0 → q=p := by
  let I := Icc (T-d) (T+d)
  have hI : T-d≤T+d := by linarith
  have hT : T∈I := ⟨by linarith,by linarith⟩
  have inc := fun {x y} (hx : x∈I) (hy : y∈I) (hxy : x≤y) => slope_secant hI hf hslope hx hy hxy
  have strict : StrictMonoOn f I := fun x hx y hy hxy => by
    have h := inc hx hy hxy.le
    linarith only [h,mul_pos hc (sub_pos.mpr hxy)]
  have left := inc (left_mem_Icc.mpr hI) hT hT.1
  have right := inc hT (right_mem_Icc.mpr hI) hT.2
  have ends : (0:ℝ) ∈ Icc (f (T-d)) (f (T+d)) := by
    constructor <;> linarith [left,right,(abs_le.mp herr).1,(abs_le.mp herr).2]
  have cont : ContinuousOn f I := by simpa [I,uIcc_of_le hI] using hf.continuousOn
  obtain ⟨p,hp,hf0⟩ := intermediate_value_Icc hI cont ends
  refine ⟨strict,p,hp,hf0,?_,fun q hq hq' => strict.injOn hq hp (hq'.trans hf0.symm)⟩
  rw [le_div_iff₀ hc]
  rcases le_total p T with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; nlinarith [inc hp hT h,(abs_le.mp herr).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; nlinarith [inc hT hp h,(abs_le.mp herr).1]

end CircleFiniteWidth.ReLUResonanceRoots
