module
public import ReLUPreRelease
import all ReLUUniformTracking
import all ReLUMirroredLocalization
import Mathlib.Tactic

/-! The quadratic Duhamel source vanishes in probability at fluctuation
scale. All probabilities are those of the original mirrored experiment. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set CircleTangentDrift
open scoped Topology
namespace CircleFiniteWidth.ReLUPreRelease
open ReLULocalization ReLUMirroredLocalization ReLUExperiment ReLUTubeProbability
open ReLUResonance N3RateData

private theorem confidence (η : ℝ) (hη : 0<η) :
    ∃ M : ℝ, 0≤M ∧ ∀ᶠ L : ℕ in atTop,
      (law L).real (sampleGood 3 L (radius target L) (M/widthRoot L))ᶜ ≤ η := by
  obtain ⟨M,hM,hcut⟩ := ReLUUniformTracking.choose_cutoff 3 hη
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_localizable target (by decide) M,
    ReLUUniformTracking.tube_small target hη] with L hL hs ht
  have hc := contraction_pos (N:=3) (by decide)
  have hR : 0 ≤ initialSize target := norm_nonneg _
  have hρ : 0 ≤ radius target L := by unfold radius radiusFactor; positivity
  have h := sampleGood_failure (N:=3) hL hρ hs.1 (div_nonneg hM (widthRoot_pos hL).le) hs.2.1
  rw [gram_tail_scale hL M] at h
  exact h.trans ((add_le_add hcut ht).trans_eq (by ring))

theorem quadratic_bound {L : ℕ} (hL : 0 < L) (Z : Trajectories L) (P : Physical target Z)
    (z : Sample L) {M : ℝ} (hM : 0≤M)
    (h : SeedBounds target z (M/widthRoot L)) (hρ : radius target L≤1)
    (hb : 2*(M/widthRoot L)+112*radius target L ≤ contraction 3) :
    let τ := SmoothBias.rate false
    let T := zeroTime (rate0 τ) (rate1 τ)
    |widthRoot L*quadraticTerm z Z false T| ≤
      (‖proj‖ * (2*M) * trackFactor target M * T)/widthRoot L := by
  intro τ T
  have hT : 0≤T := (time_pos rate_orders.1).le
  have hr := widthRoot_pos hL
  have hp := scaled_tracking (by decide : 3≤3) (by decide : Odd 3) hL P hM h hρ hb false hT
  have hs : ‖ReLUMirroredLocalization.kernel 3 false - initialOp (N:=3) τ (initial z)‖ ≤
      2*(M/widthRoot L) := by rw [norm_sub_rev]; exact h.gram false
  let K := ReLUMirroredLocalization.kernel 3 false
  let A := initialOp (N:=3) τ (initial z)
  let r := fun t => gridR target (Z false z t)
  let f := modeState τ
  have rate : 0 ≤ rate1 τ := by have := slow_bounds;dsimp [τ,SmoothBias.rate];linarith [this.2.2.1]
  have point (t) (ht : t ∈ uIoc 0 T) : ‖wgt (rate1 τ) T t*proj ((K-A) (r t-f t))‖ ≤
      ‖proj‖*(2*(M/widthRoot L)*(trackFactor target M/widthRoot L)) := by
    have hm : t ∈ Icc 0 T := by simpa [uIcc_of_le hT] using uIoc_subset_uIcc ht
    have htr := hp.1 t hm
    rw [exact_modes] at htr
    have w1 : |wgt (rate1 τ) T t| ≤ 1 := by
      rw [wgt,abs_of_pos (exp_pos _),exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr rate) (sub_nonneg.mpr hm.2)
    rw [Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul_of_nonneg_right w1 (abs_nonneg _)).trans
    rw [one_mul]
    exact (product_bound K A _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hs htr (norm_nonneg _) (by positivity)) (norm_nonneg _))
  have bd := intervalIntegral.norm_integral_le_of_norm_le_const point
  simp only [sub_zero,abs_of_nonneg hT,Real.norm_eq_abs] at bd
  rw [abs_mul,abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left bd hr.le).trans_eq (by field_simp)

/-- The probability bound also applies to arbitrary sample-dependent choices
among physical Clarke trajectories. -/
theorem quadratic_vanish (Z : ∀ L, Trajectories L) (P : ∀ L, Physical target (Z L))
    {δ : ℝ} (hδ : 0<δ) :
    let τ := SmoothBias.rate false
    let T := zeroTime (rate0 τ) (rate1 τ)
    Tendsto (fun L : ℕ => (law L).real {z | δ < |widthRoot L*quadraticTerm z (Z L) false T|})
      atTop (𝓝 0) := by
  intro τ T
  apply tendsto_order.2
  constructor
  · intro s hs; exact Eventually.of_forall fun L => hs.trans_le measureReal_nonneg
  · intro η hη
    obtain ⟨M,hM,hconf⟩ := confidence (η/2) (by linarith)
    have van : Tendsto (fun L : ℕ => (‖proj‖*(2*M)*trackFactor target M*T)/widthRoot L)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop widthRoot_infty
    filter_upwards [hconf,van.eventually_le_const hδ,eventually_gt_atTop (0:ℕ),
      eventually_localizable target (by decide) M] with L hh hsmall hL hl
    apply lt_of_le_of_lt ((measureReal_mono (μ:=law L) ?_).trans hh) (by linarith)
    intro z hz hg
    have g := ReLUUniformTracking.seed_bounds hL target (div_nonneg hM (widthRoot_pos hL).le) hg
    exact hz.not_ge ((quadratic_bound hL (Z L) (P L) z hM g hl.1 hl.2.2).trans hsmall)

end CircleFiniteWidth.ReLUPreRelease
