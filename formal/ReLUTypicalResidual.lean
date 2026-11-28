module
public import ReLUTargetModes
public import ReLUUniformTracking
public import ReLUFacePhysical
import all ReLUMirroredLocalization
import all ReLULocalization
import all ReLUUniformTracking
import all ReLUExperiment
import all CircleTangentDrift
import Mathlib.Tactic

/-! Deterministic raw (unscaled coordinate sup norm) residual budgets for
the one-face ODE on the shared Gaussian localization event. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real CircleTangentDrift CircleFlowPath
open CircleFiniteWidth.ReLUExperiment CircleFiniteWidth.ReLULocalization
open CircleFiniteWidth.ReLUMirroredLocalization CircleFiniteWidth.ReLUUniformTracking
open CircleFiniteWidth.ReLUTargetModes
open scoped Topology
namespace CircleFiniteWidth.ReLUTypicalResidual

def gamma (N : ℕ) (β : ℝ) (L : ℕ) :=
  sqrt N*((2*(1/sqrt (widthRoot L))+112*radius (target N β) L)*(initialSize (target N β)/contraction N))

theorem gamma_zero (N : ℕ) (β : ℝ) : Tendsto (gamma N β) atTop (𝓝 0) := by
  have hr : Tendsto (radius (target N β)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop widthRoot_infty
  have hu : Tendsto (fun L => 1/√(widthRoot L)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp widthRoot_infty)
  unfold gamma
  simpa only [mul_zero,zero_mul,add_zero] using
    ((((hu.const_mul 2).add (hr.const_mul 112)).mul_const (initialSize (target N β)/contraction N)).const_mul (sqrt N))

private theorem raw_norm {N : ℕ} [NeZero N] (v : Fin N → ℝ) :
    ‖v‖  ≤  sqrt N * ‖rmsCoordinates v‖ := by
  have hs : 0 < sqrt (N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hs.le (norm_nonneg _))).2
  intro i
  have h := PiLp.norm_apply_le (rmsCoordinates v) i
  change ‖v i / sqrt N‖  ≤  _ at h
  rw [norm_div,Real.norm_eq_abs (sqrt _),abs_of_nonneg hs.le,div_le_iff₀ hs] at h
  exact h.trans_eq (mul_comm _ _)

private theorem subtract {N : ℕ} (v w : Fin N → ℝ) :
    rmsCoordinates (v-w)=rmsCoordinates v-rmsCoordinates w := by
  ext i
  change (v i-w i)/sqrt N=v i/sqrt N-w i/sqrt N
  ring

/-- The same deterministic raw sup-norm errors work at every horizon,
every physical seed on G, and both learning rates. -/
theorem raw_bounds {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (β : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ Z : Trajectories L, Physical (target N β) Z →
      ∀ z ∈ typicalSet (target N β) L, ∀ (q : Bool) (t : ℝ), 0 ≤ t →
        let r := residual (circleInput N) (target N β) (1/sqrt (L+L:ℕ)) (Z q z t)
        ‖r‖  ≤  sqrt N*initialSize (target N β) ∧
        ‖r-raw N (SmoothBias.rate q) β t‖  ≤  gamma N β L := by
  let y := target N β
  let c := contraction N
  have hc : 0<c := contraction_pos (NeZero.pos N)
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have hr : Tendsto (radius y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop widthRoot_infty
  have hu : Tendsto (fun L => 1/√(widthRoot L)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp widthRoot_infty)
  have bu := ((hu.const_mul 2).add (hr.const_mul 112)).eventually_le_const (by simpa using hc)
  filter_upwards [eventually_gt_atTop (0:ℕ),hr.eventually_le_const (by norm_num : (0:ℝ)<1),bu] with L hL small budget
  intro Z P z hz q t ht r
  let u := 1/√(widthRoot L)
  have h := seed_bounds hL y (show 0 ≤ u by positivity) hz
  have loc := physical_localize hn ho hL P h small budget q ht
  have tt : t∈Icc 0 t := ⟨ht,le_rfl⟩
  have coord : ‖rmsCoordinates r‖  ≤  initialSize y := (loc.decay t tt).trans
    (mul_le_of_le_one_right hR (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le ht))))
  refine ⟨(raw_norm r).trans (mul_le_mul_of_nonneg_left coord (sqrt_nonneg _)),?_⟩
  have track := (physical_tracking hn ho hL P h small budget q ht).1 t tt
  rw [reference_eq] at track
  apply (raw_norm _).trans
  rw [subtract]
  exact mul_le_mul_of_nonneg_left (track.trans (mul_le_mul_of_nonneg_right
    (add_le_add (h.gram q) le_rfl) (div_nonneg hR hc.le))) (sqrt_nonneg _)

/-- Error budget in the exact normalization of approximate_physical_window. -/
def windowBudget {N L : ℕ} (β : ℝ) (z₀ : State (L+L)) (j : Fin (L+L)) :=
  (radius (target N β) L*length z₀ j/|z₀ (j,0)|)*(sqrt N*initialSize (target N β))+gamma N β L

theorem window_error {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (β : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ Z : Trajectories L, Physical (target N β) Z →
      ∀ z∈typicalSet (target N β) L, ∀ (q : Bool) (T : ℝ) (j : Fin (L+L)),
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        let v := Z q z 0
        let r := residual (circleInput N) (target N β) (1/sqrt (L+L:ℕ)) (Z q z t)
        ((radius (target N β) L * length v j)/|v (j,0)|)*‖r‖ + ‖r-raw N (SmoothBias.rate q) β t‖  ≤
          windowBudget (N:=N) β v j := by
  filter_upwards [raw_bounds hn ho β] with L h
  intro Z P z hz q T j
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  have b := h Z P z hz q t ht.1.le
  have c := contraction_pos (NeZero.pos N)
  have hR : 0 ≤ initialSize (target N β) := norm_nonneg _
  have hr : 0 ≤ radius (target N β) L := by dsimp [radius,radiusFactor]; positivity
  exact add_le_add (mul_le_mul_of_nonneg_left b.1
    (div_nonneg (mul_nonneg hr (sqrt_nonneg _)) (abs_nonneg _))) b.2

/-- A marked subsequence with bounded relative motion has a vanishing
one-face ODE perturbation as soon as its relative motion tends to zero. -/
theorem windowBudget_zero {N : ℕ} (β : ℝ) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (z : (n : ℕ) → State (L n+L n)) (j : (n : ℕ) → Fin (L n+L n))
    (small : Tendsto (fun n => radius (target N β) (L n)*length (z n) (j n)/|z n (j n,0)|) atTop (𝓝 0)) :
    Tendsto (fun n => windowBudget (N:=N) β (z n) (j n)) atTop (𝓝 0) := by
  unfold windowBudget
  simpa only [zero_mul,zero_add,Function.comp_apply] using
    (small.mul_const (sqrt N*initialSize (target N β))).add ((gamma_zero N β).comp hL)

end CircleFiniteWidth.ReLUTypicalResidual
