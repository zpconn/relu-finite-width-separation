module

public import MirrorDrift
public import MirroredMoments
public import CircleTangentDrift
import all MirrorParity
import all MirroredMoments
import Mathlib.Tactic

/-! Empirical Gram and population-row movement at the physical width 2L.
The bound uses the mean of initial fourth powers over independent pairs. -/
public section
noncomputable section
open MeasureTheory Set MirrorParity CircleTangentDrift CircleFiniteWidth.MirroredMoments
namespace CircleFiniteWidth.SmoothKernelMotion

@[expose] def kick (L : ℕ) : ℝ := (Real.sqrt (2*(L:ℝ)))⁻¹

theorem kick_sq {L : ℕ} (hL : 0 < L) : kick L ^ 2 = 1/(2*(L:ℝ)) := by
  rw [kick,inv_pow,Real.sq_sqrt (by positivity),one_div]

theorem entry {L N : ℕ} (hL : 0 < L) {τ T A B : ℝ} (x : Fin L → Fin N → Site)
    (u v : Fin L → Site) (r : ℝ → Fin N → ℝ) (P M : Fin L → ℝ → Param)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : ContinuousOn r (Icc 0 T))
    (hinit : ∀ j, M j 0 = reflect (P j 0))
    (hP : ∀ j s, s ∈ Icc 0 T → HasDerivAt (P j) (kick L • field τ (r s) (x j) (P j s)) s)
    (hM : ∀ j s, s ∈ Icc 0 T → HasDerivAt (M j) (kick L • field τ (r s) (x j) (M j s)) s)
    (hfield : ∀ j R p, ‖field τ R (x j) p‖ ≤ A*‖R‖*(1+‖p‖))
    (hdrift : ∀ j R p q, |drift τ (u j) (v j) (x j) (R,p)-drift τ (u j) (v j) (x j) (R,q)| ≤
      B*‖R‖*(1+‖p‖+‖q‖)^3*‖p-q‖)
    (hsmall : |kick L| * A * residualArea r T ≤ 1/2) :
    |empirical ((kick L)^2) τ u v P M T - empirical ((kick L)^2) τ u v P M 0| ≤
      (54*A*B*(residualArea r T)^2)*moment 4 (fun j => P j 0)/(2*L) := by
  let D := 108*A*B*(residualArea r T)^2
  let C := fun j => D*weight (P j 0)^4
  have pair (j : Fin L) := mirrored_residual_area_bound (x j) (u j) (v j) r (P j) (M j)
    hT hA hB hr (hinit j) (hP j) (hM j) (hfield j) (hdrift j) hsmall
  have hp (j : Fin L) :
      |(kernel τ (u j) (v j) (P j T)+kernel τ (u j) (v j) (M j T)) -
        (kernel τ (u j) (v j) (P j 0)+kernel τ (u j) (v j) (M j 0))| ≤ C j*(kick L)^2 :=
    (pair j).trans_eq (by dsimp [C,D,weight]; ring)
  apply (empirical_quadratic ((kick L)^2) τ (kick L) T u v P M C hp).trans_eq
  rw [abs_of_nonneg (sq_nonneg _),kick_sq hL]
  simp only [C,D,moment, ← Finset.mul_sum]
  ring

/-- Integrate a uniform entry bound without changing its constant. -/
theorem circle_entry {L : ℕ} {c τ t E : ℝ} (u : ℝ → Fin L → Site) (v : Fin L → Site)
    (P M : Fin L → ℝ → Param)
    (h0 : Integrable (fun a => empirical c τ (u a) v P M 0) angles)
    (ht : Integrable (fun a => empirical c τ (u a) v P M t) angles)
    (h : ∀ᵐ a ∂angles, |empirical c τ (u a) v P M t - empirical c τ (u a) v P M 0| ≤ E) :
    |circleRow c τ u v P M t-circleRow c τ u v P M 0| ≤ E := by
  let _ : IsFiniteMeasure angles := by
    unfold angles
    infer_instance
  have hi := circleRow_quadratic c τ 1 t u v P M h0 ht (integrable_const E) (by simpa using h)
  have hmass : angles.real univ = 2*Real.pi := by
    simp [Measure.real,angles,Real.volume_Icc,Real.pi_pos.le]
  apply hi.trans_eq
  rw [integral_const,hmass,smul_eq_mul]
  field_simp

/-- Entrywise control of the coupled row and Gram controls the two operators
used by the residual and the angular readout, in RMS coordinates. -/
theorem operators {N : ℕ} (hN : 0 < N) {e : ℝ} (he : 0 ≤ e)
    (K J : Matrix (Fin N) (Fin N) ℝ) (q p : Fin N → ℝ)
    (hK : ∀ i j, |K i j - J i j| ≤ e) (hq : ∀ i, |q i - p i| ≤ e) :
    ‖gramOp K - gramOp J‖ ≤ e ∧ ‖rowOp q - rowOp p‖ ≤ e := by
  rw [← gramOp_sub,← rowOp_sub]
  exact ⟨gramOp_norm hN he hK, rowOp_norm hN he hq⟩

end CircleFiniteWidth.SmoothKernelMotion
