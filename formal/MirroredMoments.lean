module

public import SmoothCoercivity
import all SmoothCoercivity
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Moments under the actual independent-pair initialization. The powers
in the bounds apply to each individual pair before averaging across width. -/

public section
noncomputable section
open MirrorParity MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CircleFiniteWidth.MirroredMoments
open SmoothCoercivity

@[expose] def weight (p : Param) := 1 + ‖p‖

theorem weight_one_le (p : Param) : 1 ≤ weight p := le_add_of_nonneg_right (norm_nonneg _)

theorem weight_memLp (d : ℕ) : MemLp weight d gaussianParam := by
  let g := gaussianReal 0 1
  have hi : MemLp id (d : ℝ≥0∞) g := memLp_id_gaussianReal' d (by simp)
  have fst : MeasurePreserving Prod.fst gaussianParam g := measurePreserving_fst
  have snd : MeasurePreserving Prod.snd gaussianParam (g.prod g) := measurePreserving_snd
  have w1 : MeasurePreserving Prod.fst (g.prod g) g := measurePreserving_fst
  have w2 : MeasurePreserving Prod.snd (g.prod g) g := measurePreserving_snd
  have a : MemLp (fun p : Param => ‖p.1‖) d gaussianParam := (hi.comp_measurePreserving fst).norm
  have b : MemLp (fun p : Param => ‖p.2.1‖) d gaussianParam := (hi.comp_measurePreserving (w1.comp snd)).norm
  have c : MemLp (fun p : Param => ‖p.2.2‖) d gaussianParam := (hi.comp_measurePreserving (w2.comp snd)).norm
  have h := (((memLp_const (μ := gaussianParam) (p := d) (1:ℝ)).add a).add b).add c
  apply h.mono' (show Continuous weight by unfold weight; fun_prop).aestronglyMeasurable
  apply ae_of_all
  intro p
  change ‖1+‖p‖‖ ≤ 1+‖p.1‖+‖p.2.1‖+‖p.2.2‖
  rw [Real.norm_of_nonneg (by positivity)]
  change 1+max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) ≤ _
  grind [norm_nonneg p.1, norm_nonneg p.2.1, norm_nonneg p.2.2]

theorem weight_integrable_pow (d : ℕ) : Integrable (fun p => weight p ^ d) gaussianParam := by
  have h := (weight_memLp d).integrable_norm_pow'
  have he (p : Param) : ‖weight p‖ = weight p := Real.norm_of_nonneg (zero_le_one.trans (weight_one_le _))
  simpa only [he] using h

@[expose] def moment {L : ℕ} (d : ℕ) (z : Fin L → Param) := (∑ j, weight (z j)^d)/(L:ℝ)

theorem moment_integrable (L d : ℕ) : Integrable (moment (L := L) d) (samples gaussianParam L) := by
  have h (j : Fin L) : Integrable (fun z : Fin L → Param => weight (z j)^d) (samples gaussianParam L) :=
    (measurePreserving_eval (fun _ : Fin L => gaussianParam) j).integrable_comp_of_integrable (weight_integrable_pow d)
  exact (integrable_finsetSum _ fun j _ => h j).div_const _

theorem moment_mean {L : ℕ} (hL : 0 < L) (d : ℕ) :
    ∫ z, moment (L := L) d z ∂samples gaussianParam L = ∫ p, weight p^d ∂gaussianParam := by
  have one (j : Fin L) : ∫ z : Fin L → Param, weight (z j)^d ∂samples gaussianParam L =
      ∫ p, weight p^d ∂gaussianParam := by
    let m := measurePreserving_eval (fun _ : Fin L => gaussianParam) j
    have h := (weight_integrable_pow d).aestronglyMeasurable
    rw [← m.map_eq] at h
    exact (integral_map m.measurable.aemeasurable h).symm.trans
      (congrArg (fun μ => ∫ p, weight p^d ∂μ) m.map_eq)
  have h (j : Fin L) : Integrable (fun z : Fin L → Param => weight (z j)^d) (samples gaussianParam L) :=
    (measurePreserving_eval (fun _ : Fin L => gaussianParam) j).integrable_comp_of_integrable (weight_integrable_pow d)
  simp only [moment,integral_div,integral_finsetSum _ fun j _ => h j,one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (L:ℝ) ≠ 0 by exact_mod_cast hL.ne']

theorem squared_moment {L : ℕ} (hL : 0 < L) (d : ℕ) (z : Fin L → Param) :
    (moment d z)^2 ≤ moment (2*d) z := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => weight (z j)^d)
  simp only [Finset.card_univ,Fintype.card_fin,← pow_mul, Nat.mul_comm d 2] at h
  unfold moment
  rw [div_pow,div_le_div_iff₀ (pow_pos hl _) hl]
  calc
    _ ≤ ((L:ℝ) * ∑ j, weight (z j)^(2*d))*L := mul_le_mul_of_nonneg_right h hl.le
    _ = _ := by ring

/-- The product of the second and fourth sample moments in the dynamical
readout estimate is uniformly integrable using a single eighth moment. -/
theorem drift_moment_majorant {L : ℕ} (hL : 0 < L) (z : Fin L → Param) :
    (1+moment 2 z)*moment 4 z ≤ 2*moment 8 z := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have mono {i j : ℕ} (h : i ≤ j) : moment i z ≤ moment j z := by
    unfold moment
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ =>
      pow_le_pow_right₀ (weight_one_le (z k)) h) hl.le
  have h1 : 1 ≤ moment 4 z := by
    have h := mono (show 0 ≤ 4 by decide)
    simpa [moment,hl.ne'] using h
  have hsq := squared_moment hL 4 z
  norm_num at hsq
  have h24 := mono (show 2 ≤ 4 by decide)
  have h48 := mono (show 4 ≤ 8 by decide)
  nlinarith [mul_nonneg (sub_nonneg.mpr h24) (show 0 ≤ moment 4 z by linarith)]

/-- Integrate the dynamical comparison on any retained set. The common
constant is explicitly twice the eighth moment of a single Gaussian triple. -/
theorem expected_drift {L : ℕ} (hL : 0 < L) {D : (Fin L → Param) → ℝ}
    {G : Set (Fin L → Param)} (hG : MeasurableSet G)
    {C m : ℝ} (hC : 0 ≤ C) (hm : 0 < m)
    (hbound : ∀ z ∈ G, |D z| ≤ (C/m)*((1+moment 2 z)*moment 4 z)) :
    |∫ z in G, D z ∂samples gaussianParam L| ≤
      (2*C*(∫ p, weight p^8 ∂gaussianParam))/m := by
  let μ := samples gaussianParam L
  have hnon : 0 ≤ 2*C/m := by positivity
  have hdom := (moment_integrable L 8).const_mul (2*C/m)
  have h : ∀ᵐ z ∂μ.restrict G, ‖D z‖ ≤ (2*C/m)*moment 8 z := by
    filter_upwards [ae_restrict_mem (μ := μ) hG] with z hz
    calc
      _ ≤ _ := hbound z hz
      _ ≤ (C/m)*(2*moment 8 z) := mul_le_mul_of_nonneg_left
        (drift_moment_majorant hL z) (div_nonneg hC hm.le)
      _ = _ := by ring
  calc
    _ ≤ ∫ z in G, (2*C/m)*moment 8 z ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le hdom.integrableOn h
    _ ≤ ∫ z, (2*C/m)*moment 8 z ∂μ := integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun z => mul_nonneg hnon (by unfold moment; positivity)) hdom
    _ = _ := by rw [integral_const_mul]; dsimp [μ]; rw [moment_mean hL]; ring

end CircleFiniteWidth.MirroredMoments
