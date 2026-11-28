module
public import SmoothBias
public import SmoothPathsExistence
public import SmoothReadout
import all SmoothPathsExistence
import all SmoothProblem
import all SmoothStaticAtom
import all SmoothStaticTaylor
import all SmoothEnergy
import all SmoothReadout
import all MirrorParity
import all SmoothKernelMotion
import Mathlib.Tactic

/-! Uniform all-seed finite-time second moments for the actual two-rate observables,
centered at the finite-time population predictor. Both rates use the same Gaussian
seed. All constants are independent of the number of pairs and of the horizon. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set MirrorParity CircleTangentDrift CircleSmoothStatic CircleFlowPath
open CircleFiniteWidth.SmoothBias CircleFiniteWidth.SmoothStaticAtom CircleFiniteWidth.SmoothGoodDynamics
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.SmoothKernelMotion CircleFiniteWidth.SmoothPathsExistence
open CircleFiniteWidth.SmoothEnergy CircleFiniteWidth.SmoothReadout
open scoped NNReal
namespace CircleFiniteWidth.SmoothBiasRms

/-- A single bound works for every nonnegative finite observation time and the
infinite-time population reference. The inverse belongs to the population Gram. -/
theorem reference_bound {N : ℕ} {M : Model} {lam : ℝ} (hl : 0<lam) (gap : PopulationGap N M lam)
    (y : Fin N → ℝ) : ∃ C : ℝ, 0≤C ∧ ∀ t, admissible t → |reference M y t|≤C := by
  let B := fun q => ‖(populationAtom N M (SmoothBias.rate q)).2‖*((1/lam)*‖rmsCoordinates y‖)
  have pp (q : Bool) : 0≤B q := by dsimp [B]; positivity
  refine ⟨(N:ℝ)^2*(B false+B true),mul_nonneg (sq_nonneg _) (add_nonneg (pp _) (pp _)),?_⟩
  intro t ht
  have atRate (q : Bool) : |observable (rmsCoordinates y) t (populationAtom N M (SmoothBias.rate q))|≤B q := by
    let x := populationAtom N M (SmoothBias.rate q)
    let v := rmsCoordinates y
    change |observable v t x|≤‖x.2‖*((1/lam)*‖v‖)
    cases t with
    | none =>
      exact (x.2.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((x.1.inverse.le_opNorm v).trans (mul_le_mul_of_nonneg_right ((gap q).inverse_bound hl) (norm_nonneg v)))
        (norm_nonneg _))
    | some T =>
      exact (CircleSmoothStatic.row_area x.2 (residual_contDiff x.1 v).continuous ht).trans
        (mul_le_mul_of_nonneg_left (CircleSmoothStatic.residual_area (gap q) hl ht v) (norm_nonneg _))
  unfold reference paired
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (atRate false) (atRate true))) (sq_nonneg _)

private theorem kick_eq (L : ℕ) : kick L=1/sqrt (L+L:ℝ) := by simp [kick,two_mul]

def canonicalY {N L : ℕ} (M : Model) (y : Fin N → ℝ) (q : Bool) (t : ℝ) (z : Sample L) :=
  readout M z (positive M (SmoothBias.rate q) z y) (negative M (SmoothBias.rate q) z y) t

theorem smooth_canonical {L N : ℕ} (σ : ℝ → ℝ) (hσ : ContDiff ℝ 3 σ) (y : Fin N → ℝ)
    (q : Bool) (t : ℝ) (z : Sample L) :
    canonicalY (.smooth σ hσ) y q t z =
      circleReadout σ (state (.smooth σ hσ) (SmoothBias.rate q) z y t) := by
  simp only [canonicalY,readout,kick_eq]
  exact
    smooth_angular_physical σ hσ (state (.smooth σ hσ) (SmoothBias.rate q) z y) t

theorem frozen_canonical {L N : ℕ} (y : Fin N → ℝ) (q : Bool) (t : ℝ) (z : Sample L) :
    canonicalY .frozen y q t z =
      frozenReadout (state .frozen (SmoothBias.rate q) z y 0) (state .frozen (SmoothBias.rate q) z y t) := by
  let s := (sampleEquiv L).symm z
  have hidden (j : Fin L) : (s (j,1),s (j,2))=(z j).2 := by
    have v := congrFun ((sampleEquiv L).apply_symm_apply z) j
    exact congrArg Prod.snd v
  rw [state_init _ (rate_pos q)]
  simp only [canonicalY,readout,kick_eq]
  simpa only [hidden] using!
    frozen_angular_physical s (state .frozen (SmoothBias.rate q) z y) t

/-- Single-rate estimates on the canonical physical paths. For smooth models the
only growth assumption used is a bound for the first activation derivative. -/
private theorem single_canonical {N : ℕ} (M : Model) (D : ℝ≥0) (growth : M.growth D)
    (y : Fin N → ℝ) :
    ∃ B : ℝ, 0≤B ∧ ∀ q L, 0<L → ∀ T, 0≤T →
      MemLp (canonicalY (L:=L) M y q T) 2 (samples gaussianParam L) ∧
      sqrt (∫ z, (canonicalY (L:=L) M y q T z)^2 ∂samples gaussianParam L)≤B*(1+T) := by
  have ly : 0≤loss y := by unfold loss; positivity
  have rateLe (q : Bool) : max 1 (SmoothBias.rate q)≤2 := by cases q <;> norm_num [SmoothBias.rate]
  cases M with
  | smooth σ hσ =>
    have h1 (z : ℝ) : |deriv σ z|≤(D:ℝ) := (growth (0:Param) (0:Plane) (by simp)).2 z
    refine ⟨3*((1+2*loss y)*(|σ 0|+3*D)),by positivity,?_⟩
    intro q L hL T ht
    let z := fun (w : Sample L) => state (.smooth σ hσ) (SmoothBias.rate q) w y
    have data (w : Sample L) := state_coordinate_data (.smooth σ hσ) (rate_pos q) w y ht
    have b := sample_physical_rms hL (rate_pos q) ht σ (hσ.of_le (by norm_num)) h1 (circleGrid N) y z
      (fun w => state_init _ (rate_pos q) w y) (state_measurable _ (rate_pos q) y T ht)
      (fun w => (data w).1) (fun w => by
        simpa only [z,odeField,SmoothNetworkExistence.field,kick_eq] using! (data w).2)
    simp_rw [funext (smooth_canonical σ hσ y q T)]
    refine ⟨b.1,b.2.trans ?_⟩
    have v := mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right (rateLe q) ly) 1)
      (by positivity : 0≤|σ 0|+3*(D:ℝ))
    nlinarith only [mul_le_mul_of_nonneg_right v (show 0≤1+T by linarith)]
  | frozen =>
    refine ⟨9*(1+2*loss y),by positivity,?_⟩
    intro q L hL T ht
    let z := fun (w : Sample L) => state .frozen (SmoothBias.rate q) w y
    have data (w : Sample L) := state_coordinate_data .frozen (rate_pos q) w y ht
    have b := frozen_sample_physical_rms hL (rate_pos q) ht (circleGrid N) y z
      (fun w => state_init _ (rate_pos q) w y) (state_measurable _ (rate_pos q) y T ht)
      (fun w => (data w).1) (fun w => by
        simp only [z,state_init _ (rate_pos q),fun i => congrFun (frozenFeature_eq_linearSite (initial w) (circleGrid N)) i]
        simpa only [odeField,SmoothNetworkExistence.field,kick_eq,frozen_acts] using (data w).2)
    simp_rw [funext (frozen_canonical y q T)]
    refine ⟨b.1,b.2.trans ?_⟩
    gcongr
    exact rateLe q

theorem observed_canonical {L N : ℕ} {M : Model} {y : Fin N → ℝ} {P Q : Branch L}
    (h : Physical M y P Q) (q : Bool) (z : Sample L) (T : ℝ) (ht : 0≤T) :
    observed M P Q z q (some T) = canonicalY M y q T z := by
  have matchPaths := paths_eq_canonical M (rate_pos q) z y (h.paths q z)
  change CircleSmoothDuhamel.angularOutput (kick L) (query M z) _ _ T =
    CircleSmoothDuhamel.angularOutput (kick L) (query M z) _ _ T
  simp only [CircleSmoothDuhamel.angularOutput,CircleSmoothDuhamel.output,
    fun j => (matchPaths j T ht).1,fun j => (matchPaths j T ht).2]

/-- The true signed finite-time error, including its deterministic population
center, has a uniform linear-in-time RMS envelope at every positive width.
No coercivity assumption is imposed on the empirical flow or on the sample. -/
theorem finite_rms {N : ℕ} {M : Model} {lam : ℝ} (hl : 0<lam) (gap : PopulationGap N M lam)
    {D : ℝ≥0} (growth : M.growth D) (y : Fin N → ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ L : ℕ, 0<L → ∀ P Q : Branch L, Physical M y P Q →
    ∀ T : ℝ, 0≤T →
    let F := fun z => contrast N M P Q (some T) z-reference M y (some T)
    MemLp F 2 (samples gaussianParam L) ∧
    sqrt (∫ z, F z^2 ∂samples gaussianParam L)≤K*(1+T) := by
  obtain ⟨C,hC,ref⟩ := reference_bound hl gap y
  obtain ⟨B,hB,single⟩ := single_canonical M D growth y
  refine ⟨(N:ℝ)^2*(B+B)+C,by positivity,?_⟩
  intro L hL P Q h T ht F
  have yb (q : Bool) := single q L hL T ht
  have v := signedError_rms (yb false).1 (yb true).1 N (reference M y (some T))
  have fe : F=signedError N (canonicalY M y false T) (canonicalY M y true T) (reference M y (some T)) := by
    funext z
    simp only [F,contrast,paired,fun q z => observed_canonical h q z T ht,signedError]
  rw [fe]
  refine ⟨v.1,v.2.trans ?_⟩
  have cy := ref (some T) ht
  have cc : C≤C*(1+T) := by nlinarith [mul_nonneg hC ht]
  have m := mul_le_mul_of_nonneg_left (add_le_add (yb false).2 (yb true).2) (sq_nonneg (N:ℝ))
  linarith only [m,cy,cc]

end CircleFiniteWidth.SmoothBiasRms
