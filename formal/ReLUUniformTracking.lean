module
public import ReLUMirroredLocalization
public import ReLULocalizationEvent
import all ReLULocalizationEvent
import Mathlib.Tactic

/-! Uniform log-free residual and derivative tracking on the product law of
the independent mirrored pairs. The certificate is stated on a measurable
initial set so no measurable choice of gate representatives or of a maximizing
time is required. -/
@[expose] public section
noncomputable section
namespace CircleFiniteWidth.ReLUUniformTracking
open Real MeasureTheory Set Filter CircleFlowPath CircleTangentDrift
open ReLULocalization ReLUMirroredLocalization ReLUExperiment ReLUTubeProbability
open scoped Topology

theorem seed_bounds {N L : ℕ} [NeZero N] (hL : 0 < L) (y : Fin N → ℝ)
    {u : ℝ} (hu : 0 ≤ u) {z : Sample L} (hz : z ∈ sampleGood N L (radius y L) u) :
    SeedBounds y z u := by
  obtain ⟨hE,hM,hp,hA⟩ := sampleGood_physical hL hu hz
  exact ⟨hE,hM,hp,hA⟩

private theorem choose_cutoff (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ 2*((N+1:ℝ)^2+1)*(2*exp (-(M^2/73728))) ≤ η/2 := by
  have grows : Tendsto (fun M : ℝ => M^2/73728) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).atTop_div_const (by norm_num)
  have dec := Real.tendsto_exp_neg_atTop_nhds_zero.comp grows
  have bd := ((dec.const_mul 2).const_mul (2*((N+1:ℝ)^2+1))).eventually_le_const
    (show 2*((N+1:ℝ)^2+1)*(2*0)<η/2 by linarith)
  exact ((eventually_ge_atTop (0:ℝ)).and bd).exists

private theorem tube_small {N : ℕ} [NeZero N] (y : Fin N → ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, N*exp (-(L:ℝ)*radius y L) ≤ η/2 := by
  have hc := contraction_pos (NeZero.pos N)
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have hA : 0 < radiusFactor y/2 := by unfold radiusFactor; positivity
  have dec := Real.tendsto_exp_neg_atTop_nhds_zero.comp (widthRoot_infty.const_mul_atTop hA)
  have bd := (dec.const_mul (N:ℝ)).eventually_le_const (show (N:ℝ)*0 < η/2 by linarith)
  filter_upwards [bd,eventually_gt_atTop (0:ℕ)] with L h hL
  simpa only [tube_tail_scale hL y,Function.comp_apply] using h

/-- Tightness at the inverse square root of the total width. One measurable
seed set works for both learning rates, all measurable physical trajectories,
every horizon, and every compatible gate choice in the localization statement. -/
theorem tight {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (y : Fin N → ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∀ᶠ L : ℕ in atTop, ∃ G : Set (Sample L), MeasurableSet G ∧
      (law L).real Gᶜ ≤ η ∧
      ∀ Z : Trajectories L, Physical y Z → ∀ z ∈ G, ∀ q (T : ℝ), 0≤T →
      Localized y (Z q z) (SmoothBias.rate q) T (contraction N) (radius y L) (initialSize y) ∧
      let r := fun t => gridR y (Z q z t)
      let f := reference (kernel N q) (rmsCoordinates (-y))
      (∀ t ∈ Icc 0 T, ‖r t-f t‖ ≤ B/widthRoot L) ∧
      (∀ᵐ t : ℝ, t ∈ Icc 0 T → ‖deriv r t-deriv f t‖ ≤ B/widthRoot L) := by
  obtain ⟨M,hM,hcut⟩ := choose_cutoff N hη
  refine ⟨trackFactor y M,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_localizable y (NeZero.pos N) M,
    tube_small y hη] with L hL hloc htail
  set u := M/widthRoot L with hu
  have hU : 0 ≤ u := div_nonneg hM (widthRoot_pos hL).le
  have hc := contraction_pos (NeZero.pos N)
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have hρ : 0 ≤ radius y L := by unfold radius radiusFactor; positivity
  refine ⟨sampleGood N L (radius y L) u, sampleGood_measurable N L hL _ _, ?_,?_⟩
  · have bound := sampleGood_failure (N:=N) hL hρ hloc.1 hU hloc.2.1
    rw [hu,gram_tail_scale hL M] at bound
    exact bound.trans ((add_le_add hcut htail).trans_eq (by ring))
  · intro Z P z hz q T hT
    have good := seed_bounds hL y hU hz
    exact ⟨physical_localize hn ho hL P good hloc.1 hloc.2.2 q hT,
      scaled_tracking hn ho hL P hM good hloc.1 hloc.2.2 q hT⟩


/-- The polynomially exceptional event uses the same width-dependent
threshold for all tail powers. -/
def typicalSet {N : ℕ} [NeZero N] (y : Fin N → ℝ) (L : ℕ) : Set (Sample L) :=
  sampleGood N L (radius y L) (1/sqrt (widthRoot L))

theorem typicalSet_measurable {N L : ℕ} [NeZero N] (y : Fin N → ℝ) (hL : 0 < L) :
    MeasurableSet (typicalSet y L) := sampleGood_measurable N L hL _ _

theorem typicalSet_failure {N : ℕ} [NeZero N] (y : Fin N → ℝ) (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℕ in atTop, (law L).real (typicalSet y L)ᶜ ≤ C/(L+L:ℝ)^D := by
  have hc := contraction_pos (NeZero.pos N)
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have hA : 0 < radiusFactor y := by unfold radiusFactor; positivity
  exact good_superpolynomial N hA D

theorem typical_localization {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (y : Fin N → ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ Z : Trajectories L, Physical y Z → ∀ z ∈ typicalSet y L,
      ∀ q (T : ℝ), 0≤T →
      Localized y (Z q z) (SmoothBias.rate q) T (contraction N) (radius y L) (initialSize y) := by
  have hr : Tendsto (radius y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop widthRoot_infty
  have hu : Tendsto (fun L => 1/sqrt (widthRoot L)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp widthRoot_infty)
  have h := ((hu.const_mul 2).add (hr.const_mul 112)).eventually_le_const
    (by simpa using contraction_pos (NeZero.pos N))
  filter_upwards [eventually_gt_atTop (0:ℕ),hr.eventually_le_const (by norm_num : (0:ℝ)<1),h]
    with L hL hs hb
  intro Z P z hz q T hT
  exact physical_localize hn ho hL P (seed_bounds hL y (by positivity) hz) hs hb q hT

end CircleFiniteWidth.ReLUUniformTracking
