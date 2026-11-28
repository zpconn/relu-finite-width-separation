module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-! The elementary fixed-grid power gap used in the all-seed path-length estimate.
The number of strata is fixed by the input grid and is independent of width. -/

@[expose] public section
namespace CircleStrataGap

/-- The gain in the loss exponent from an empty interval of powers. -/
noncomputable def gap (G : ℕ) : ℝ := 1 / (8 * ((G : ℝ) + 1))

theorem gap_pos (G : ℕ) : 0 < gap G := by unfold gap; positivity

theorem gap_le_eighth (G : ℕ) : gap G ≤ 1 / 8 := by
  unfold gap
  apply one_div_le_one_div_of_le (by norm_num)
  have h : (0 : ℝ) ≤ G := by positivity
  linarith

theorem gap_mul (G : ℕ) : ((G : ℝ) + 1) * gap G = 1 / 8 := by
  unfold gap
  have h : (G : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Among G+1 consecutively spaced open bands of powers, at least one omits
every one of the G amplitudes. Boundaries belong to the allowed alternatives. -/
theorem exists_power_gap {G : ℕ} (A : Fin G → ℝ) {ν : ℝ}
    (hν : 0 < ν) (h1 : ν ≤ 1) :
    ∃ p : ℝ, 1 / 4 ≤ p ∧ p + gap G ≤ 3 / 8 ∧
      ∀ g, ν ^ p ≤ A g ∨ A g ≤ ν ^ (p + gap G) := by
  classical
  let start : Fin (G + 1) → ℝ := fun i => 1 / 4 + i.val * gap G
  have order {i j : Fin (G + 1)} (hij : i < j) : start i + gap G ≤ start j := by
    have hn : i.val + 1 ≤ j.val := hij
    have hr : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hn
    dsimp [start]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (gap_pos G).le]
  have empty : ∃ i, ∀ g, ν ^ (start i) ≤ A g ∨ A g ≤ ν ^ (start i + gap G) := by
    by_contra! full
    choose owner hleft hright using full
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt owner (by simp)
    have disjoint {k l : Fin (G + 1)} (hkl : k < l) (h : owner k = owner l) : False := by
      have pow_le := Real.rpow_le_rpow_of_exponent_ge hν h1 (order hkl)
      have left := hleft l
      rw [← h] at left
      exact (not_lt_of_ge (pow_le.trans (hright k).le)) left
    exact (lt_or_gt_of_ne hne).elim (fun h => disjoint h heq) (fun h => disjoint h heq.symm)
  obtain ⟨i, hi⟩ := empty
  refine ⟨start i, ?_, ?_, hi⟩
  · dsimp [start]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (gap_pos G).le)
  · have hn : i.val ≤ G := Nat.lt_succ_iff.mp i.isLt
    have hr : (i.val : ℝ) ≤ G := by exact_mod_cast hn
    dsimp [start]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (gap_pos G).le, gap_mul G]

/-- The same result indexed directly by the network's finite pattern type. -/
theorem exists_power_gap_fintype {ι : Type*} [Fintype ι] (A : ι → ℝ) {ν : ℝ}
    (hν : 0 < ν) (h1 : ν ≤ 1) :
    ∃ p : ℝ, 1 / 4 ≤ p ∧ p + gap (Fintype.card ι) ≤ 3 / 8 ∧
      ∀ g, ν ^ p ≤ A g ∨ A g ≤ ν ^ (p + gap (Fintype.card ι)) := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨p,hp,hq,h⟩ := exists_power_gap (A ∘ e.symm) hν h1
  exact ⟨p,hp,hq,fun g => by simpa [Function.comp_def] using h (e g)⟩

/-- The empty band raises every pure power in the projected residual estimate
above one. The mixed term containing the residual itself is absorbed by a square. -/
theorem residual_square_bound {G : ℕ} {ν p E U V W H : ℝ}
    (hν : 0 < ν) (h1 : ν ≤ 1) (hp : 1 / 4 ≤ p) (hq : p + gap G ≤ 3 / 8)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (bound : E ^ 2 ≤ U * ν ^ (2 * (1 - p)) + V * ν ^ (1 + (p + gap G)) +
      H * ν * E + W * ν ^ (1 + (p + gap G) - p)) :
    E ^ 2 ≤ (2 * (U + V + W) + H ^ 2) * ν ^ (1 + gap G) := by
  have hd := gap_pos G
  have hde := gap_le_eighth G
  have t₁ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hν h1
      (show 1 + gap G ≤ 2 * (1 - p) by linarith)) hU
  have t₂ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hν h1
      (show 1 + gap G ≤ 1 + (p + gap G) by linarith)) hV
  have t₃ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hν h1
      (show 1 + gap G ≤ 1 + (p + gap G) - p by linarith)) hW
  have t₄ : H ^ 2 * ν ^ 2 ≤ H ^ 2 * ν ^ (1 + gap G) := by
    rw [← Real.rpow_two ν]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hν h1 (by linarith)) (sq_nonneg H)
  nlinarith [sq_nonneg (E - H * ν)]

/-- The remaining term in the loss difference is the residual paired with
the weak-stratum output. Its two powers also have the same strict gain. -/
theorem residual_pairing_bound {G : ℕ} {ν E H C U D : ℝ}
    (hν : 0 < ν) (h1 : ν ≤ 1) (hH : 0 ≤ H) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hE : E ≤ C * ν ^ ((1 + gap G) / 2))
    (hD : D ≤ U * ν ^ 2 + H * ν * E) :
    D ≤ (U + H * C) * ν ^ (1 + gap G) := by
  have hd := gap_le_eighth G
  have t₁ : U * ν ^ 2 ≤ U * ν ^ (1 + gap G) := by
    rw [← Real.rpow_two ν]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hν h1 (by linarith)) hU
  have t₂ : ν * ν ^ ((1 + gap G) / 2) ≤ ν ^ (1 + gap G) := by
    calc
      _ = ν ^ ((1 : ℝ) + (1 + gap G) / 2) := by rw [Real.rpow_add hν, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hν h1 (by linarith)
  have hscale := mul_le_mul_of_nonneg_left t₂ (mul_nonneg hH hC)
  have hprod := mul_le_mul_of_nonneg_left hE (mul_nonneg hH hν.le)
  nlinarith

/-- Fixed geometric lists have a uniform positive lower bound on their
positive entries, including the case in which every entry is zero. -/
theorem finite_positive_floor {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i, 0 < b i → c ≤ b i := by
  classical
  let values := insert 1 ((Finset.univ.image b).filter (0 < ·))
  have hv : values.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨values.min' hv, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), ?_⟩
  · have hm := Finset.min'_mem values hv
    rcases Finset.mem_insert.mp hm with eq | mem
    · rw [eq]; norm_num
    · exact (Finset.mem_filter.mp mem).2
  · intro i hi
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩))

/-- The reciprocal exponent used when integrating the inverse speed at
a finite set of critical loss levels. -/
noncomputable def lossPower (G : ℕ) : ℝ := (1 + gap G)⁻¹

theorem lossPower_mem_Ioo (G : ℕ) : lossPower G ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := gap_pos G
  constructor
  · exact inv_pos.mpr (by linarith)
  · exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Convert the pointwise loss defect to the gradient-inequality exponent. -/
theorem defect_to_speed (G : ℕ) {D K ν : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hν : 0 ≤ ν) (h : D ≤ K * ν ^ (1 + gap G)) :
    D ^ lossPower G ≤ K ^ lossPower G * ν := by
  have hpow := Real.rpow_le_rpow hD h (lossPower_mem_Ioo G).1.le
  have hg : 1 + gap G ≠ 0 := by have := gap_pos G; linarith
  simpa [Real.mul_rpow hK (Real.rpow_nonneg hν _), ← Real.rpow_mul hν,
    lossPower, mul_inv_cancel₀ hg] using hpow

end CircleStrataGap
