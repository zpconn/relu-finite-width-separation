module

public import MirrorParity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import all MirrorParity
import Mathlib.Tactic

/-! Control against accumulated residual, uniform in elapsed training time.
All parameter equations here use the nonlinear field from MirrorParity. -/

public section
noncomputable section
open MeasureTheory Set
namespace MirrorParity

/-- Length of the forcing clock of a fixed training residual. -/
@[expose] def residualArea {N : ℕ} (r : ℝ → Fin N → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, ‖r s‖

theorem residualArea_nonneg {N : ℕ} (r : ℝ → Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ residualArea r t := intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _

private theorem displacement_from_clock {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} {r : ℝ → Fin N → ℝ} {P V : ℝ → E}
    {T A : ℝ} (hT : 0 ≤ T) (hr : ContinuousOn r (Icc 0 T))
    (hV : ContinuousOn V (Icc 0 T)) (hP : ∀ s ∈ Icc 0 T, HasDerivAt P (V s) s)
    (hbound : ∀ s ∈ Icc 0 T, ‖V s‖ ≤ A * ‖r s‖) :
    ‖P T-P 0‖ ≤ A * residualArea r T := by
  have hV' : IntervalIntegrable V volume 0 T :=
    (uIcc_of_le hT ▸ hV : ContinuousOn V (uIcc 0 T)).intervalIntegrable
  have hclock : IntervalIntegrable (fun s => A*‖r s‖) volume 0 T :=
    (uIcc_of_le hT ▸ continuousOn_const.mul hr.norm :
      ContinuousOn (fun s => A*‖r s‖) (uIcc 0 T)).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hP s
    (by simpa only [uIcc_of_le hT] using hs)) hV']
  simpa only [residualArea, intervalIntegral.integral_const_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le hT
      (ae_of_all _ fun s hs => hbound s ⟨hs.1.le,hs.2⟩) hclock)

/-- Closing the displacement estimate against the maximum displacement on the
actual path avoids any maximum over the initial Gaussian sample. -/
theorem displacement_of_small_kick {N : ℕ} {τ ε T A : ℝ}
    (x : Fin N → Site) (r : ℝ → Fin N → ℝ) (P : ℝ → Param)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hr : ContinuousOn r (Icc 0 T))
    (hP : ∀ s ∈ Icc 0 T, HasDerivAt P (ε • field τ (r s) x (P s)) s)
    (hfield : ∀ u p, ‖field τ u x p‖ ≤ A*‖u‖*(1+‖p‖))
    (hsmall : |ε| *A*residualArea r T ≤ 1/2) :
    ∀ t ∈ Icc 0 T, ‖P t-P 0‖ ≤ 2*|ε| *A*residualArea r T*(1+‖P 0‖) := by
  have hpc : ContinuousOn P (Icc 0 T) := fun s hs => (hP s hs).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    (hpc.sub (continuousOn_const (c := P 0))).norm
  let M := ‖P z-P 0‖
  have hmax' (s : ℝ) (hs : s ∈ Icc 0 T) : ‖P s-P 0‖ ≤ M := hmax hs
  have hpbound (s : ℝ) (hs : s ∈ Icc 0 T) : ‖P s‖ ≤ ‖P 0‖+M := by
    calc
      _ = ‖(P s-P 0)+P 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖P s-P 0‖+‖P 0‖ := norm_add_le ..
      _ ≤ _ := by linarith [hmax' s hs]
  have sub : Icc 0 z ⊆ Icc 0 T := Icc_subset_Icc (le_refl _) hz.2
  have velCont : ContinuousOn (fun s => ε • field τ (r s) x (P s)) (Icc 0 z) :=
    (continuousOn_const (c := ε)).smul (((field_contDiff_one τ x).continuous.comp_continuousOn
      (hr.prodMk hpc)).mono sub)
  have hvel (s : ℝ) (hs : s ∈ Icc 0 z) :
      ‖ε • field τ (r s) x (P s)‖ ≤ (|ε| *A*(1+‖P 0‖+M))*‖r s‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |ε| *(A*‖r s‖*(1+‖P s‖)) := mul_le_mul_of_nonneg_left (hfield _ _) (abs_nonneg _)
      _ ≤ |ε| *(A*‖r s‖*(1+‖P 0‖+M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hpbound s (sub hs)])
          (mul_nonneg hA (norm_nonneg _))) (abs_nonneg _)
      _ = _ := by ring
  have hM := displacement_from_clock hz.1 (hr.mono sub) velCont
    (fun s hs => hP s (sub hs)) hvel
  have hu : residualArea r z ≤ residualArea r T :=
    intervalIntegral.integral_mono_interval (le_refl _) hz.1 hz.2
      (ae_of_all _ fun _ => norm_nonneg _) ((uIcc_of_le hT ▸ hr.norm :
        ContinuousOn (fun s => ‖r s‖) (uIcc 0 T)).intervalIntegrable)
  have hmn : 0 ≤ M := norm_nonneg _
  have hg : 0 ≤ |ε| *A*(1+‖P 0‖+M) := by positivity
  have hmain : M ≤ (|ε| *A*residualArea r T)*(1+‖P 0‖+M) := by
    exact (hM.trans (mul_le_mul_of_nonneg_left hu hg)).trans_eq (by ring)
  intro t ht
  apply (hmax' t ht).trans
  nlinarith only [hmain, mul_le_mul_of_nonneg_right hsmall hmn]

@[simp] theorem norm_reflect_param (p : Param) : ‖reflect p‖ = ‖p‖ := by
  change max ‖-p.1‖ ‖p.2‖ = max ‖p.1‖ ‖p.2‖
  rw [norm_neg]

/-- A mirrored pair's empirical kernel increment is quadratic in inverse
root width times the squared residual area and its fourth initial moment.
Both branches use precisely the same residual at every physical time. -/
theorem mirrored_residual_area_bound {N : ℕ} {τ ε T A B : ℝ}
    (x : Fin N → Site) (u v : Site) (r : ℝ → Fin N → ℝ) (P M : ℝ → Param)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : ContinuousOn r (Icc 0 T))
    (hinit : M 0 = reflect (P 0))
    (hP : ∀ s ∈ Icc 0 T, HasDerivAt P (ε • field τ (r s) x (P s)) s)
    (hM : ∀ s ∈ Icc 0 T, HasDerivAt M (ε • field τ (r s) x (M s)) s)
    (hfield : ∀ R p, ‖field τ R x p‖ ≤ A*‖R‖*(1+‖p‖))
    (hdrift : ∀ R p q, |drift τ u v x (R,p) - drift τ u v x (R,q)| ≤
      B*‖R‖*(1+‖p‖+‖q‖)^3*‖p-q‖)
    (hsmall : |ε| *A*residualArea r T ≤ 1/2) :
    |(kernel τ u v (P T)+kernel τ u v (M T)) -
      (kernel τ u v (P 0)+kernel τ u v (M 0))| ≤
        108*A*B*(1+‖P 0‖)^4 * ε^2 * (residualArea r T)^2 := by
  let U := residualArea r T
  let J := 1+‖P 0‖
  have hU : 0 ≤ U := residualArea_nonneg r hT
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hi : ‖M 0‖ = ‖P 0‖ := by rw [hinit,norm_reflect_param]
  have each (Q : ℝ → Param) (hQ0 : ‖Q 0‖ = ‖P 0‖)
      (hQ : ∀ t ∈ Icc 0 T, HasDerivAt Q (ε • field τ (r t) x (Q t)) t)
      (s : ℝ) (hs : s ∈ Icc 0 T) :
      |drift τ u v x (r s,Q s)-drift τ u v x (r s,Q 0)| ≤
        54 * A * B * J^4 * |ε| * U * ‖r s‖ := by
    have hd := displacement_of_small_kick x r Q hT hA hr hQ hfield hsmall s hs
    rw [hQ0] at hd
    have hd' : ‖Q s-Q 0‖ ≤ J := by
      apply hd.trans
      change 2*|ε| *A*U*J ≤ J
      nlinarith only [mul_le_mul_of_nonneg_right hsmall hJ]
    have hp : 1+‖Q s‖+‖Q 0‖ ≤ 3*J := by
      have ht : ‖Q s‖ ≤ ‖Q s-Q 0‖+‖Q 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (Q s-Q 0) (Q 0)
      rw [hQ0] at ht ⊢
      dsimp [J] at hd' ⊢
      linarith
    calc
      _ ≤ _ := hdrift (r s) (Q s) (Q 0)
      _ ≤ B*‖r s‖*(3*J)^3*(2*|ε| *A*U*J) := by
        apply mul_le_mul _ hd (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp _) (by positivity)
      _ = _ := by ring
  let F := fun s => kernel τ u v (P s)+kernel τ u v (M s)
  let V := fun s => ε*(drift τ u v x (r s,P s)+drift τ u v x (r s,M s))
  have hpc : ContinuousOn P (Icc 0 T) := fun s hs => (hP s hs).continuousAt.continuousWithinAt
  have hmc : ContinuousOn M (Icc 0 T) := fun s hs => (hM s hs).continuousAt.continuousWithinAt
  have hdc := (drift_contDiff_one τ u v x).continuous
  have hc : ContinuousOn V (Icc 0 T) := (continuousOn_const (c := ε)).mul
    ((hdc.comp_continuousOn (hr.prodMk hpc)).add (hdc.comp_continuousOn (hr.prodMk hmc)))
  have derivF (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt F (V s) s := by
    have dP := (kernel_differentiable τ u v (P s)).hasFDerivAt.comp_hasDerivAt s (hP s hs)
    have dM := (kernel_differentiable τ u v (M s)).hasFDerivAt.comp_hasDerivAt s (hM s hs)
    simpa only [V,F,drift,Function.comp_def,Pi.add_def,map_smul,smul_eq_mul,mul_add] using! dP.add dM
  have speed (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖V s‖ ≤ (108*A*B*J^4*ε^2*U)*‖r s‖ := by
    have hp := each P rfl hP s hs
    have hm := each M hi hM s hs
    have h0 : drift τ u v x (r s,M 0) = -drift τ u v x (r s,P 0) := by rw [hinit,drift_reflect]
    let d := fun Q : ℝ → Param => drift τ u v x (r s,Q s)-drift τ u v x (r s,Q 0)
    have hv : V s = ε*(d P+d M) := by dsimp [V,d]; rw [h0]; ring
    rw [hv, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |ε| * (_+_) := mul_le_mul_of_nonneg_left
        ((abs_add_le (d P) (d M)).trans (add_le_add hp hm)) (abs_nonneg _)
      _ = _ := by rw [← sq_abs ε]; ring
  exact (displacement_from_clock hT hr hc derivF speed).trans_eq (by dsimp [U,J]; ring)

end MirrorParity
