module
public import ReLUExperiment
import all ReLUExperiment
import Mathlib.Tactic

/-! Remove the localization event for actual live endpoint observables at fixed
grid size. The single polynomial probability order 80 already suffices. -/
public section
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace CircleFiniteWidth.ReLUExperiment

theorem exceptional_bound {N : ℕ} (y : Fin N → ℝ) (hN : 0<N) (c A : ℝ) (hA : 0≤A) :
    ∃ B : ℝ, 0≤B ∧ ∀ (L : ℕ), 0<L → ∀ (Z : Trajectories L), Physical y Z →
    ∀ G : Set (Sample L), (law L).real Gᶜ ≤ A/(L:ℝ)^80 →
    |sqrt (2*(L:ℝ))*(∫ z in Gᶜ, c-contrast N Z z ∂law L)| ≤ B/L := by
  obtain ⟨K,hK,H⟩ := endpoint_rms y hN c
  refine ⟨2*K*sqrt A,by positivity,?_⟩
  intro L hL Z hz G hg
  have hl : 0<(L:ℝ) := by exact_mod_cast hL
  have ho : (1:ℝ)≤L := by exact_mod_cast hL
  obtain ⟨hp,hr⟩ := H L hL Z hz
  have hb := CircleSmoothExceptional.abs_restricted_mean hp Gᶜ
  have hs := sqrt_le_sqrt hg
  rw [sqrt_div hA,show (L:ℝ)^80=((L:ℝ)^40)^2 by rw [←pow_mul],
    sqrt_sq (pow_nonneg hl.le 40)] at hs
  have sqbound : sqrt (2*(L:ℝ)) ≤ 2*L := by
    apply (sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [mul_nonneg hl.le (sub_nonneg.mpr ho)]⟩
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  calc
    _ ≤ (2*(L:ℝ))*(K*(L:ℝ)^38*(sqrt A/(L:ℝ)^40)) :=
      mul_le_mul sqbound (hb.trans (mul_le_mul hr hs (sqrt_nonneg _) (by positivity)))
        (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem discard_exceptional {N : ℕ} (y : Fin N → ℝ) (hN : 0<N) (c : ℝ)
    (Z : (L : ℕ) → Trajectories L) (hZ : ∀ L, Physical y (Z L))
    (G : (L : ℕ) → Set (Sample L)) (A : ℝ) (hA : 0≤A)
    (bad : ∀ᶠ L : ℕ in atTop, (law L).real (G L)ᶜ ≤ A/(L:ℝ)^80) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*(∫ z in (G L)ᶜ, c-contrast N (Z L) z ∂law L))
      atTop (𝓝 0) := by
  obtain ⟨B,_,H⟩ := exceptional_bound y hN c A hA
  apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat B)
  filter_upwards [bad,eventually_gt_atTop (0:ℕ)] with L hb hl
  exact H L hl (Z L) (hZ L) (G L) hb

theorem remove_localization {N : ℕ} (y : Fin N → ℝ) (hN : 0<N)
    (Z : (L : ℕ) → Trajectories L) (hZ : ∀ L, Physical y (Z L))
    (G : (L : ℕ) → Set (Sample L)) (meas : ∀ L, MeasurableSet (G L))
    (A : ℝ) (hA : 0≤A) (bad : ∀ᶠ L : ℕ in atTop, (law L).real (G L)ᶜ ≤ A/(L:ℝ)^80)
    {k : ℝ} (retained : Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*(∫ z in G L,
      SmoothBias.reference .frozen y none-contrast N (Z L) z ∂law L)) atTop (𝓝 k)) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*shortfall y (Z L)) atTop (𝓝 k) := by
  let c := SmoothBias.reference .frozen y none
  have h := retained.add (discard_exceptional y hN c Z hZ G A hA bad)
  rw [add_zero] at h
  apply h.congr'
  obtain ⟨K,_,H⟩ := endpoint_rms y hN c
  filter_upwards [eventually_gt_atTop (0:ℕ)] with L hl
  have hi := ((H L hl (Z L) (hZ L)).1).integrable (by norm_num)
  change sqrt (2*(L:ℝ))*_ + sqrt (2*(L:ℝ))*_ = _
  rw [←mul_add,integral_add_compl (meas L) hi]
  congr 1
  have hm : Integrable (contrast N (Z L)) (law L) := by
    have eq : contrast N (Z L) = fun z => c-(c-contrast N (Z L) z) := by funext z; ring
    rw [eq]; exact (integrable_const _).sub hi
  rw [integral_sub (integrable_const _) hm,integral_const]
  simp [shortfall,slope,c]

end CircleFiniteWidth.ReLUExperiment
