module
public import SmoothExceptional
public import MirroredMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import all SmoothCoercivity
import Mathlib.Tactic

/-! Signed means for the two copies on a common event. Splitting the
selected and exceptional seeds never integrates an uncontrolled interpolant
on the complement of the event. -/
noncomputable section
public section
open MeasureTheory Set Real
namespace CircleFiniteWidth.SmoothMean
open SmoothCoercivity MirroredMoments

theorem exp_bound_div {b L : ℝ} (hb : 0<b) (hl : 0<L) :
    exp (-b*L) ≤ (1/b)/L := by
  rw [neg_mul,Real.exp_neg, inv_eq_one_div,div_div,one_div_le_one_div (by positivity) (by positivity)]
  linarith only [Real.add_one_le_exp (b*L)]

theorem good_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Set Ω} (hG : MeasurableSet G) {B b L : ℝ} (hB : 0≤B) (hb : 0<b) (hL : 0<L)
    (hl : 2*(B/b) ≤ L) (bad : μ.real Gᶜ ≤ B*exp (-b*L)) :
    1/2 ≤ μ.real G ∧ μ.real Gᶜ ≤ (B/b)/L := by
  have t := bad.trans (mul_le_mul_of_nonneg_left (exp_bound_div hb hL) hB)
  have e : μ.real Gᶜ ≤ (B/b)/L := t.trans_eq (by ring)
  have hh : (B/b)/L ≤ 1/2 := (div_le_iff₀ hL).2 (by linarith)
  constructor
  · have hs := measureReal_add_measureReal_compl hG (μ := μ)
    rw [probReal_univ] at hs
    linarith
  · exact e

/-- Restricted integrability of the actual dynamical discrepancy follows
from the Gaussian eighth moment even when the exceptional endpoint diverges. -/
theorem dynamic_integrable {L : ℕ} (hL : 0<L) {G : Set (Fin L → MirrorParity.Param)}
    (mg : MeasurableSet G) {D : (Fin L → MirrorParity.Param) → ℝ} {C m : ℝ}
    (hm : 0<m) (hc : 0≤C) (meas : AEStronglyMeasurable D ((samples gaussianParam L).restrict G))
    (h : ∀ z∈G, |D z| ≤ C/m*((1+moment 2 z)*moment 4 z)) :
    IntegrableOn D G (samples gaussianParam L) := by
  apply ((moment_integrable L 8).const_mul (2*C/m)).integrableOn.mono' meas
  filter_upwards [ae_restrict_mem (μ := samples gaussianParam L) mg] with z hz
  calc
    _ ≤ _ := h z hz
    _ ≤ C/m*(2*moment 8 z) := mul_le_mul_of_nonneg_left
      (drift_moment_majorant hL z) (div_nonneg hc hm.le)
    _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The empirical predictor enters solely through the restricted good-event
static error and the physical comparison on that same set. -/
theorem single_copy {G : Set Ω} {Y E : Ω → ℝ} {c H J m : ℝ}
    (hD : IntegrableOn (fun z => Y z - E z) G μ) (hE : IntegrableOn (fun z => E z-c) G μ)
    (hd : |∫ z in G, Y z-E z ∂μ| ≤ H/m) (he : |∫ z in G, E z-c ∂μ| ≤ J/m) :
    IntegrableOn Y G μ ∧ |∫ z in G, Y z-c ∂μ| ≤ (H+J)/m := by
  have hsum : (fun z => Y z-c) = fun z => (Y z-E z)+(E z-c) := by funext z; ring
  have hi : IntegrableOn (fun z => Y z-c) G μ := by
    rw [hsum]
    exact hD.add hE
  refine ⟨?_,?_⟩
  · convert hi.add (integrable_const (μ := μ.restrict G) c) using 1
    ext z
    simp
  · rw [hsum,integral_add hD hE,add_div]
    exact (abs_add_le ..).trans (add_le_add hd he)

theorem two_copies {G : Set Ω} (N : ℕ) (Y : Bool → Ω → ℝ) (c H : Bool → ℝ) {m : ℝ}
    (hi : ∀ q, IntegrableOn (Y q) G μ)
    (he : ∀ q, |∫ z in G, Y q z - c q ∂μ| ≤ H q/m) :
    |∫ z in G, (N:ℝ)^2*(Y false z-Y true z)-(N:ℝ)^2*(c false-c true) ∂μ| ≤
      (N:ℝ)^2*(H false+H true)/m := by
  have h (z : Ω) : (N:ℝ)^2*(Y false z-Y true z)-(N:ℝ)^2*(c false-c true) =
      (N:ℝ)^2*((Y false z-c false)-(Y true z-c true)) := by ring
  simp_rw [h]
  rw [integral_const_mul]
  have hib (q : Bool) : IntegrableOn (fun z => Y q z-c q) G μ := (hi q).sub (integrable_const _)
  rw [integral_sub (hib false) (hib true),abs_mul,abs_of_nonneg (sq_nonneg (N:ℝ))]
  apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (he false) (he true))) (sq_nonneg (N:ℝ))).trans_eq
  ring

omit [IsProbabilityMeasure μ] in
/-- Fixed-time measurable readouts give measurability of a possibly
nonintegrable smooth endpoint on the full law. -/
theorem restricted_endpoint_measurable {G : Set Ω} (hG : MeasurableSet G)
    {Y : ℕ → Ω → ℝ} {X : Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (hlim : ∀ ω∈G, Filter.Tendsto (fun n => Y n ω) Filter.atTop (nhds (X ω))) :
    AEStronglyMeasurable X (μ.restrict G) := by
  apply aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop) (f := Y)
    (fun n => (hY n).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=μ) hG] with ω hω using hlim ω hω

end CircleFiniteWidth.SmoothMean
