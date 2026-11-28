module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Integrating errors on the exceptional initialization event of the
mirrored network. The bounds use the true second moment over all seeds. -/

public section
open MeasureTheory Set
noncomputable section

namespace CircleSmoothExceptional

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Cauchy–Schwarz on a set of rare seeds, retaining the sign of the
observable until the absolute value in the conclusion. -/
theorem abs_restricted_mean {D : Ω → ℝ} (hD : MemLp D 2 μ) (A : Set Ω) :
    |∫ ω in A, D ω ∂μ| ≤ Real.sqrt (∫ ω, D ω ^ 2 ∂μ) * Real.sqrt (μ.real A) := by
  have hr : MemLp D 2 (μ.restrict A) := hD.mono_measure Measure.restrict_le_self
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ.restrict A)
    Real.HolderConjugate.two_two (by simpa using hr)
    (by simpa using (memLp_const (μ := μ.restrict A) (p := 2) (1 : ℝ)))
  have hs : (∫ ω in A, D ω ^ 2 ∂μ) ≤ ∫ ω, D ω ^ 2 ∂μ :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _) hD.integrable_sq
  calc
    |∫ ω in A, D ω ∂μ| ≤ ∫ ω in A, ‖D ω‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ.restrict A) D)
    _ ≤ Real.sqrt (∫ ω in A, D ω ^ 2 ∂μ) * Real.sqrt (μ.real A) := by
      simpa [Real.sqrt_eq_rpow, Real.rpow_two, sq_abs, Measure.real,
        Real.norm_eq_abs] using h
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _)

/-- With a linear-in-time RMS bound on the error and an exponentially rare
exceptional set, a quarter of the probability exponent gives an explicit
deterministic training window. -/
theorem exponential_window {D : Ω → ℝ} (hD : MemLp D 2 μ) {A : Set Ω}
    {m b C K t : ℝ} (hm : 0 < m) (hb : 0 < b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hA : μ.real A ≤ C * Real.exp (-(b*m)))
    (hR : Real.sqrt (∫ ω, D ω ^ 2 ∂μ) ≤ K*(1+t))
    (ht : t ≤ Real.exp (b*m/4)) :
    |∫ ω in A, D ω ∂μ| ≤ (8*K*Real.sqrt C/b)/m := by
  have htime : 1+t ≤ 2*Real.exp (b*m/4) := by
    have he : 1 ≤ Real.exp (b*m/4) := Real.one_le_exp (by positivity)
    linarith
  have hprob := Real.sqrt_le_sqrt hA
  rw [Real.sqrt_mul hC, ← Real.exp_half] at hprob
  have hden : b*m/4 ≤ Real.exp (b*m/4) := by linarith [Real.add_one_le_exp (b*m/4)]
  have hrec : Real.exp (-(b*m/4)) ≤ 4/(b*m) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (mul_pos hb hm)).2
    linarith
  calc
    _ ≤ _ := abs_restricted_mean hD A
    _ ≤ (K*(2*Real.exp (b*m/4))) * (Real.sqrt C * Real.exp (-(b*m)/2)) := by
      apply mul_le_mul (hR.trans (mul_le_mul_of_nonneg_left htime hK)) hprob
        (Real.sqrt_nonneg _) (by positivity)
    _ = (2*K*Real.sqrt C) * Real.exp (-(b*m/4)) := by
      conv_rhs => rw [show -(b*m/4) = b*m/4 + -(b*m)/2 by ring, Real.exp_add]
      ring
    _ ≤ (2*K*Real.sqrt C) * (4/(b*m)) :=
      mul_le_mul_of_nonneg_left hrec (by positivity)
    _ = _ := by ring

/-- The signed good-event estimate and the energy bound combine into an
unconditional signed expectation at every deterministic time in the window. -/
theorem unconditional_window {D : Ω → ℝ} (hD : MemLp D 2 μ) {G : Set Ω}
    (hG : MeasurableSet G) {m b C K H t : ℝ} (hm : 0 < m)
    (hb : 0 < b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hg : |∫ ω in G, D ω ∂μ| ≤ H/m)
    (hbad : μ.real Gᶜ ≤ C * Real.exp (-(b*m)))
    (hR : Real.sqrt (∫ ω, D ω ^ 2 ∂μ) ≤ K*(1+t))
    (ht : t ≤ Real.exp (b*m/4)) :
    |∫ ω, D ω ∂μ| ≤ (H+8*K*Real.sqrt C/b)/m := by
  rw [← integral_add_compl hG (hD.integrable (by norm_num)), add_div]
  exact (abs_add_le ..).trans (add_le_add hg (exponential_window hD hm hb hC hK hbad hR ht))

/-- An all-seed polynomial RMS bound permits the same removal at an
infinite-time endpoint. The factorial constant depends on the degree and
the probability exponent only. -/
theorem polynomial_endpoint {D : Ω → ℝ} (hD : MemLp D 2 μ) {A : Set Ω}
    {m b C K : ℝ} (d : ℕ) (hm : 0 < m) (hb : 0 < b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hA : μ.real A ≤ C*Real.exp (-(b*m)))
    (hR : Real.sqrt (∫ ω, D ω ^ 2 ∂μ) ≤ K*m^d) :
    |∫ ω in A, D ω ∂μ| ≤ (K*Real.sqrt C*((d+1).factorial : ℝ)/(b/2)^(d+1))/m := by
  have hprob := Real.sqrt_le_sqrt hA
  rw [Real.sqrt_mul hC, ← Real.exp_half] at hprob
  have hx : 0 < b/2 := by positivity
  have h := Real.pow_div_factorial_le_exp (b/2*m) (show 0 ≤ b/2*m by positivity) (d+1)
  have hf : (0:ℝ) < (d+1).factorial := by positivity
  have he := Real.exp_pos (b/2*m)
  have hpow := (div_le_iff₀ hf).mp h
  rw [mul_pow, pow_succ m] at hpow
  have hbnd : m^d * Real.exp (-(b*m)/2) ≤ (((d+1).factorial : ℝ)/(b/2)^(d+1))/m := by
    rw [show -(b*m)/2 = -(b/2*m) by ring, Real.exp_neg, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ he hm, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hx _)]
    linarith only [show m^d*m*(b/2)^(d+1) ≤ (d+1).factorial*Real.exp (b/2*m) by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hpow]
  calc
    _ ≤ _ := abs_restricted_mean hD A
    _ ≤ K*m^d*(Real.sqrt C*Real.exp (-(b*m)/2)) :=
      mul_le_mul hR hprob (Real.sqrt_nonneg _) (by positivity)
    _ = K*Real.sqrt C*(m^d*Real.exp (-(b*m)/2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbnd (show 0 ≤ K*Real.sqrt C by positivity)).trans_eq
      (by ring)

/-- In the mirrored model the predictor is one, so dividing the restricted
signed error by the retained probability gives the conditional slope error.
The premise bounds the restricted error after centering at the population
slope. -/
theorem conditional_bias {D : Ω → ℝ} {G : Set Ω} (hD : IntegrableOn D G μ)
    {c H m : ℝ} (hprob : 1/2 ≤ μ.real G)
    (herr : |∫ ω in G, D ω-c ∂μ| ≤ H/m) :
    |(∫ ω in G, D ω ∂μ)/(μ.real G)-c| ≤ 2*H/m := by
  have hg : 0 < μ.real G := by linarith
  rw [integral_sub hD (integrable_const _), setIntegral_const, smul_eq_mul] at herr
  rw [div_sub' hg.ne', abs_div, abs_of_pos hg, div_le_iff₀ hg]
  have hH : 0 ≤ H/m := (abs_nonneg _).trans herr
  calc
    _ ≤ H/m := by simpa only [mul_comm] using herr
    _ ≤ (2*H/m)*μ.real G := by
      calc
        _ = (2*(H/m))*(1/2) := by ring
        _ ≤ (2*(H/m))*μ.real G := mul_le_mul_of_nonneg_left hprob (by positivity)
        _ = _ := by ring

end CircleSmoothExceptional
