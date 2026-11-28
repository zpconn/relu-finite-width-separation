module
public import ReLUFaceStability
import all ReLUFaceStability
import Mathlib.Tactic

/-! Weighted normal and positive-part primitives for arbitrary projected residual rows.
The weights need only be absolutely continuous. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CircleReLUFaceStability

theorem weighted_derivative_convergence {X : ℕ → ℝ → ℝ} {Y W : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hw : AbsolutelyContinuousOnInterval W a b)
    (hx : ∀ n,AbsolutelyContinuousOnInterval (X n) a b) (hy : AbsolutelyContinuousOnInterval Y a b)
    (bounded : ∀ n,∀ t ∈ Icc a b, |X n t| ≤ M)
    (lim : ∀ t ∈ Icc a b,Tendsto (fun n => X n t) atTop (𝓝 (Y t))) :
    Tendsto (fun n => ∫ t in a..b, W t*deriv (X n) t) atTop
      (𝓝 (∫ t in a..b, W t*deriv Y t)) := by
  simp_rw [hw.integral_mul_deriv_eq_deriv_mul (hx _),hw.integral_mul_deriv_eq_deriv_mul hy]
  apply ((lim b ⟨hab,le_rfl⟩).const_mul _ |>.sub ((lim a ⟨le_rfl,hab⟩).const_mul _)).sub
  simp only [intervalIntegral.integral_of_le hab]
  apply tendsto_integral_of_dominated_convergence (fun t => |deriv W t| *M)
  · intro n
    exact (hw.intervalIntegrable_deriv.mul_continuousOn (hx n).continuousOn).1.aestronglyMeasurable
  · exact (hw.intervalIntegrable_deriv.1.norm.mul_const M)
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (bounded n t ⟨ht.1.le,ht.2⟩) (abs_nonneg _)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact (lim t ⟨ht.1.le,ht.2⟩).const_mul _

/-- These two limits jointly control every fixed projected grid-row forcing, by
linearity, including the terms supported on a sliding interval. -/
theorem weighted_primitives {X : ℕ → ℝ → ℝ} {Y W : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hw : AbsolutelyContinuousOnInterval W a b)
    (hx : ∀ n,AbsolutelyContinuousOnInterval (X n) a b) (hy : AbsolutelyContinuousOnInterval Y a b)
    (bounded : ∀ n,∀ t ∈ Icc a b, |X n t| ≤ M)
    (lim : ∀ t ∈ Icc a b,Tendsto (fun n => X n t) atTop (𝓝 (Y t))) :
    Tendsto (fun n => ∫ t in a..b, W t*deriv (X n) t) atTop
      (𝓝 (∫ t in a..b, W t*deriv Y t)) ∧
    Tendsto (fun n => ∫ t in a..b, W t*deriv (fun u => max (X n u) 0) t) atTop
      (𝓝 (∫ t in a..b, W t*deriv (fun u => max (Y u) 0) t)) := by
  refine ⟨weighted_derivative_convergence hab hw hx hy bounded lim,?_⟩
  apply weighted_derivative_convergence hab hw (fun n => pos_ac (hx n)) (pos_ac hy) (M:=M)
  · intro n t ht
    rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self (X n t)) (abs_nonneg _)).trans (bounded n t ht)
  · intro t ht
    exact (lim t ht).max tendsto_const_nhds

end CircleReLUFaceStability
