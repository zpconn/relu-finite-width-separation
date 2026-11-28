module
public import ReLUPreReleaseScores
import all ReLUPreReleaseSymmetry
import all ReLUPreReleasePrimitive
import all ReLUTubeProbability
import all CircleTangentDrift
import all CircleFlowPath
import Mathlib.Tactic

/-! Uniform integrability and Borel measurability of actual and limiting
single-neuron scores in the three-node pre-release comparison. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter CircleFlowPath CircleTangentDrift MirrorParity
open scoped Topology
namespace CircleFiniteWidth.ReLUPreReleaseReduction
open ReLUPreRelease ReLUPreReleaseFaces ReLUExperiment ReLUMirroredLocalization ReLULocalization
open ReLUFaceSamples ReLUBulkExpectation

private theorem row_bound (g : Fin 3 → ℝ) (hg : ∀ i,|g i|≤1) {t : ℝ} (ht : 0≤t) (j : Fin 3) :
    |rowAction g (fun k => r k t) j|≤2 := by
  have each (l : Fin 3) : |g j*g l*MirrorParity.dot (circleGrid 3 j) (circleGrid 3 l)*r l t|≤2 := by
    have dot : |MirrorParity.dot (circleGrid 3 j) (circleGrid 3 l)| ≤ 1 := by
      rw [dot_nodes];split <;> norm_num
    simp only [abs_mul]
    have H := mul_le_mul (mul_le_mul (hg j) (hg l) (abs_nonneg _) zero_le_one) dot
      (abs_nonneg _) (by norm_num)
    simpa only [one_mul] using mul_le_mul H (r_bound l ht) (abs_nonneg _) (by norm_num)
  unfold rowAction
  rw [abs_div]
  norm_num only [show |(3:ℝ)|=3 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun j _ => each j)).trans_eq (by norm_num))

private theorem score_density_bound {L : ℕ} (i : Fin 3) (d : Bool) (z : Sample L) (j : Fin L)
    (G : Fin 3→Fin (L+L)→ℝ) (hg : ∀ k l, |G k l|≤1) {t : ℝ} (ht : 0≤t) :
    |scoreDensity i d z j G t|≤8 := by
  have hc (f : Fin 3→ℝ) (hf : ∀ k,|f k|≤1) : |contrastGate f t|≤4 := by
    have h := abs_sub_le (rowAction f (fun k => r k t) 1) 0 (rowAction f (fun k => r k t) 2)
    simp only [sub_zero,zero_sub,abs_neg] at h
    unfold contrastGate; linarith [row_bound f hf ht 1,row_bound f hf ht 2]
  dsimp only [scoreDensity];split
  · rename_i hm
    have hi : ∀ k, |startGates (N:=3) (initial z) k (particleBySign j (z j).1 !d)|≤1 := by
      intro k;have h := startGates_admissible (initial z) k (particleBySign j (z j).1 !d)
      rw [abs_of_nonneg h.1];exact h.2.1
    have h := abs_sub_le (contrastGate (fun k => G k (particleBySign j (z j).1 !d)) t) 0
      (contrastGate (fun k => startGates (initial z) k (particleBySign j (z j).1 !d)) t)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [hc (fun k => G k (particleBySign j (z j).1 !d)) (fun k => hg k (particleBySign j (z j).1 !d)),
      hc (fun k => startGates (initial z) k (particleBySign j (z j).1 !d)) hi]
  · norm_num

theorem score_bound {L : ℕ} (i : Fin 3) (d : Bool) (z : Sample L) (j : Fin L)
    (G : ℝ → Fin 3 → Fin (L+L) → ℝ)
    (hg : ∀ᵐ t : ℝ, 0<t → ∀ k l, |G t k l|≤1) :
    |score i d z j G|≤8*T := by
  have hT : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le
  have bd : ∀ᵐ t : ℝ, t ∈ uIoc 0 T → ‖W t*scoreDensity i d z j (G t) t‖≤8 := by
    filter_upwards [hg] with t g ht
    rw [uIoc_of_le hT] at ht
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (W_bound ht.2) (score_density_bound i d z j _ (g ht.1) ht.1.le)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [score,Real.norm_eq_abs,sub_zero,abs_of_nonneg hT] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae bd

theorem response_bound {X : Family} (hlip : ∀ i d p,LipschitzWith 1 (X i d p))
    (i : Fin 3) (d : Bool) (p : ReLUTubeMeasure.Marks) : |response X i d p| ≤ 3*T := by
  have hT : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le
  have wt (Y : ℝ → ℝ) (hl : LipschitzWith 1 Y) : |weighted Y|≤T := by
    rw [weighted_eq _ hl.lipschitzOnWith.absolutelyContinuousOnInterval]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (C:=1) (f:=fun t => W t*deriv Y t)
      (fun t ht => by
        rw [uIoc_of_le hT] at ht;rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_mul (W_bound ht.2) (norm_deriv_le_of_lipschitz hl (x₀:=t)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    simpa [abs_of_nonneg hT] using h
  have hx := hlip i d p
  have hp : LipschitzWith 1 (fun t => max (X i d p t) 0) :=
    by simpa [Function.comp_def] using (LipschitzWith.id.max_const (0:ℝ)).comp hx
  let k := offNode i p
  let h := initGate p
  let B := ∫ t in 0..T,W t*base i k d h t
  have hg : |h|≤1 := by unfold h initGate; split <;> norm_num
  have bB : |B|≤T := by
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (C:=1)
      (f:=fun t => W t*base i k d h t) (fun t ht => by
        rw [uIoc_of_le hT] at ht
        have hs := abs_sub_le (r k t/6) 0 (h*r i t/3)
        simp only [sub_zero,zero_sub,abs_neg,abs_div,abs_mul] at hs
        norm_num at hs
        have hu : |base i k d h t|≤1 := by
          rw [base,abs_mul,signs,one_mul]
          linarith [r_bound k ht.1.le,mul_le_mul hg (r_bound i ht.1.le) (abs_nonneg _) zero_le_one]
        simpa only [Real.norm_eq_abs,abs_mul,one_mul] using mul_le_mul (W_bound ht.2) hu
          (abs_nonneg _) zero_le_one)
    simpa [B,abs_of_nonneg hT] using h0
  let S := weighted (X i d p)
  let J := weighted (fun t => max (X i d p t) 0)
  have hs : |S-B|≤2*T := by
    have h := abs_sub_le S 0 B;simp only [sub_zero,zero_sub,abs_neg] at h; linarith [wt _ hx]
  have hj : |J-h*B|≤2*T := by
    have p := abs_sub_le J 0 (h*B);simp only [sub_zero,zero_sub,abs_neg,abs_mul] at p
    linarith [wt _ hp,mul_le_mul hg bB (abs_nonneg _) zero_le_one]
  change |(-v i*sg d)*(J-h*B)+(v k*sg d/2)*(S-B)|≤_
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_div,signs,mul_one,abs_neg]
  norm_num only [show |(2:ℝ)|=2 by norm_num]
  linarith [mul_le_mul (v_bound i) hj (abs_nonneg _) zero_le_one,
    mul_le_mul (div_le_div_of_nonneg_right (v_bound k) (by norm_num : (0:ℝ)≤2))
      hs (abs_nonneg _) (by norm_num)]

end CircleFiniteWidth.ReLUPreReleaseReduction
