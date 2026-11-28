module
public import ReLULocalization
public import ReLUExperiment
import all SmoothStaticAtom
import all FrozenPopulation
import all SmoothBias
import all ReLUExperiment
import all SmoothEnergy
import all CircleTangentDrift
import all CircleFlowPath
import all CircleGridSpectrum
import Mathlib.Tactic

/-! The deterministic localization certificate at the actual common mirrored
Gaussian initialization. There are L independent triples, and 2L physical
neurons. A separate probabilistic estimate supplies the initial event. -/
@[expose] public section
noncomputable section
namespace CircleFiniteWidth.ReLUMirroredLocalization
open Real Set Filter MeasureTheory CircleFlowPath CircleTangentDrift CircleGridSpectrum
open ReLULocalization ReLUExperiment

def kernel (N : ℕ) [NeZero N] (q : Bool) : Op N := gramOp (sampledMatrix (SmoothBias.rate q))
def contraction (N : ℕ) := (1/4:ℝ)/(π*N)^2
def initialSize {N : ℕ} (y : Fin N → ℝ) := ‖rmsCoordinates (-y)‖
def radiusFactor {N : ℕ} (y : Fin N → ℝ) := 16*(1+initialSize y)/contraction N
def radius {N : ℕ} (y : Fin N → ℝ) (L : ℕ) := radiusFactor y/sqrt (L+L:ℕ)

theorem contraction_pos {N : ℕ} (hn : 0 < N) : 0 < contraction N := by
  unfold contraction
  positivity

theorem population_kernel {N : ℕ} [NeZero N] (q : Bool) :
    kernel N q = (SmoothStaticAtom.populationAtom N .frozen (SmoothBias.rate q)).1 := by
  rw [SmoothStaticAtom.population_gram SmoothStaticAtom.frozen_growth SmoothBias.rate q,
    SmoothStaticAtom.frozen_gridEntry]
  change gramOp _ = SmoothCoercivity.gridOp (fun i j => SmoothCoercivity.population
    SmoothCoercivity.gaussianParam (SmoothCoercivity.frozenAtom SmoothBias.rate (MirrorParity.circleGrid N)) q i j)
  simp only [FrozenPopulation.frozen_gram]
  rfl

theorem kernel_coercive {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (q : Bool) (v : Grid N) :
    (2*contraction N)*‖v‖^2 ≤ inner ℝ v (kernel N q v) := by
  have hs := CirclePositiveSpectrum.coercive hn ho (SmoothBias.rate q) (SmoothBias.rate_pos q).le v
  have hq : (1/2:ℝ) ≤ SmoothBias.rate q := by cases q <;> norm_num [SmoothBias.rate]
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold contraction
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num; exact hq) (sq_nonneg _)

theorem mirror_gridR {N L : ℕ} (y : Fin N → ℝ) (z : Sample L) :
    gridR y (initial z) = rmsCoordinates (-y) := by
  unfold gridR
  congr 1
  funext i
  have hz := SmoothEnergy.mirror_prediction_zero ((SmoothReadout.sampleEquiv L).symm z)
    (fun v : ℝ => max v 0) (circleInput N i)
  have hzero : output (1/sqrt (L+L:ℕ)) (initial z) (circleInput N i)=0 := by
    simpa only [output,SmoothEnergy.prediction,one_div,div_eq_inv_mul,mul_one] using hz
  change output (1/sqrt (L+L:ℕ)) (initial z) (circleInput N i) - y i = -y i
  rw [hzero,zero_sub]

/-- The event supplied by the Gaussian initialization estimates is required
only at physical time zero. Both learning rates use the same event. -/
structure SeedBounds {N L : ℕ} [NeZero N] (y : Fin N → ℝ) (z : Sample L) (u : ℝ) : Prop where
  energy : meanEnergy (initial z)≤4
  margin : ∀ i : Fin N, marginMass (initial z) (radius y L) (circleInput N i)≤16*radius y L
  nonzero : ∀ j, 0 < length (initial z) j
  gram : ∀ q, ‖initialOp (N:=N) (SmoothBias.rate q) (initial z)-kernel N q‖ ≤ 2*u

theorem physical_localize {N L : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (hL : 0 < L)
    {y : Fin N → ℝ} {Z : Trajectories L} (P : Physical y Z)
    {z : Sample L} {u : ℝ} (h : SeedBounds y z u) (small : radius y L ≤ 1)
    (budget : 2*u+112*radius y L ≤ contraction N) (q : Bool) {T : ℝ} (hT : 0≤T) :
    Localized y (Z q z) (SmoothBias.rate q) T (contraction N) (radius y L) (initialSize y) := by
  have hn' : 0 < N := by omega
  have hm : 0 < L+L := by omega
  have hc := contraction_pos hn'
  have hs : 0 < sqrt (L+L:ℕ) := sqrt_pos.mpr (by exact_mod_cast hm)
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have hrad : 0 < radius y L := by unfold radius radiusFactor; positivity
  apply localize (kernel N q) (P.flow q z T hT) hn' hm (by cases q <;> norm_num [SmoothBias.rate])
    hT hc hrad small
  · rw [P.initial]; exact h.energy
  · rw [P.initial]; exact h.margin
  · exact kernel_coercive hn ho q
  · rw [P.initial]; exact (add_le_add_left (h.gram q) _).trans budget
  · rw [P.initial,mirror_gridR]; exact le_rfl
  · rw [P.initial]; exact h.nonzero
  · unfold radius radiusFactor
    field_simp
    nlinarith [mul_pos hc hs]

/-- The actual two-rate residual and its a.e. physical derivative track the
population semigroup, with the realized initial error measured in RMS
operator norm. The same bound works at every horizon. -/
theorem physical_tracking {N L : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (hL : 0 < L)
    {y : Fin N → ℝ} {Z : Trajectories L} (P : Physical y Z)
    {z : Sample L} {u : ℝ} (h : SeedBounds y z u) (small : radius y L ≤ 1)
    (budget : 2*u+112*radius y L ≤ contraction N) (q : Bool) {T : ℝ} (hT : 0≤T) :
    let K := kernel N q
    let r := fun t => gridR y (Z q z t)
    let f := reference K (rmsCoordinates (-y))
    let e := ‖initialOp (N:=N) (SmoothBias.rate q) (initial z)-K‖+112*radius y L
    (∀ t ∈ Icc 0 T, ‖r t-f t‖ ≤ e*(initialSize y/contraction N)) ∧
    (∀ᵐ t : ℝ, t ∈ Icc 0 T → ‖deriv r t-deriv f t‖ ≤
      e*initialSize y+‖K‖*(e*(initialSize y/contraction N))) := by
  have hcert := physical_localize hn ho hL P h small budget q hT
  have hc := contraction_pos (N:=N) (by omega)
  have hs : 0 < sqrt (L+L:ℕ) := sqrt_pos.mpr (by exact_mod_cast (show 0 < L+L by omega))
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have hrad : 0≤radius y L := by unfold radius radiusFactor; positivity
  have H := tracking (kernel N q) (P.flow q z T hT) hcert hc hrad hR hT (fun v =>
    (mul_le_mul_of_nonneg_right (by linarith : contraction N ≤ 2*contraction N) (sq_nonneg _)).trans
      (kernel_coercive hn ho q v))
  simpa only [P.initial,mirror_gridR, initialSize] using H


/-- Square root of the total physical width, including both halves. -/
def widthRoot (L : ℕ) := sqrt (L+L:ℕ)

theorem widthRoot_sq (L : ℕ) : widthRoot L^2=2*(L:ℝ) := by
  unfold widthRoot
  rw [sq_sqrt (Nat.cast_nonneg _),Nat.cast_add,two_mul]

theorem widthRoot_pos {L : ℕ} (hL : 0 < L) : 0 < widthRoot L := by
  unfold widthRoot
  exact sqrt_pos.mpr (by exact_mod_cast (show 0 < L+L by omega))

theorem widthRoot_infty : Tendsto widthRoot atTop atTop := by
  have h : Tendsto (fun L : ℕ => (2:ℝ)*(L:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num)).2 tendsto_natCast_atTop_atTop
  change Tendsto (fun L : ℕ => sqrt (L+L:ℕ)) atTop atTop
  convert tendsto_sqrt_atTop.comp h using 1
  ext L
  simp [two_mul]

theorem eventually_localizable {N : ℕ} (y : Fin N → ℝ) (hn : 0 < N) (M : ℝ) :
    ∀ᶠ L : ℕ in atTop, radius y L ≤ 1 ∧ M/widthRoot L ≤ 1 ∧
      2*(M/widthRoot L)+112*radius y L ≤ contraction N := by
  have H (a : ℝ) : Tendsto (fun L => a/widthRoot L) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop widthRoot_infty
  have hr : Tendsto (radius y) atTop (nhds 0) := H (radiusFactor y)
  have hab := (((H M).const_mul 2).add (hr.const_mul 112)).eventually_le_const
    (by simpa using contraction_pos hn)
  filter_upwards [hr.eventually_le_const (by norm_num : (0:ℝ)<1),
    (H M).eventually_le_const (by norm_num : (0:ℝ)<1),hab] with L ha hb hc
  exact ⟨ha,hb,hc⟩

theorem gram_tail_scale {L : ℕ} (hL : 0 < L) (M : ℝ) :
    -(L:ℝ)*(M/widthRoot L)^2/36864 = -(M^2/73728) := by
  field_simp [(widthRoot_pos hL).ne']
  rw [widthRoot_sq]
  ring

theorem tube_tail_scale {N L : ℕ} (hL : 0 < L) (y : Fin N → ℝ) :
    -(L:ℝ)*radius y L = -(radiusFactor y/2*widthRoot L) := by
  change -(L:ℝ)*(radiusFactor y/widthRoot L)=_
  field_simp [(widthRoot_pos hL).ne']
  nlinarith only [congrArg (fun x : ℝ => radiusFactor y*x) (widthRoot_sq L)]

/-- Constants for simultaneous two-rate path tracking, independent of width
and of the time horizon. -/
def trackFactor {N : ℕ} [NeZero N] (y : Fin N → ℝ) (M : ℝ) :=
  let a := initialSize y/contraction N
  let b := max ‖kernel N false‖ ‖kernel N true‖
  (2*M+112*radiusFactor y)*(1+a+initialSize y+b*a)

theorem scaled_tracking {N L : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (hL : 0 < L)
    {y : Fin N → ℝ} {Z : Trajectories L} (P : Physical y Z)
    {z : Sample L} {M : ℝ} (hM : 0≤M) (h : SeedBounds y z (M/widthRoot L))
    (small : radius y L ≤ 1) (budget : 2*(M/widthRoot L)+112*radius y L ≤ contraction N)
    (q : Bool) {T : ℝ} (hT : 0≤T) :
    let r := fun t => gridR y (Z q z t)
    let f := reference (kernel N q) (rmsCoordinates (-y))
    (∀ t ∈ Icc 0 T, ‖r t-f t‖ ≤ trackFactor y M/widthRoot L) ∧
    (∀ᵐ t : ℝ, t ∈ Icc 0 T → ‖deriv r t-deriv f t‖ ≤ trackFactor y M/widthRoot L) := by
  intro r f
  have hc := contraction_pos (NeZero.pos N)
  have hr := widthRoot_pos hL
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have hA : 0≤radiusFactor y := by unfold radiusFactor; positivity
  let a := initialSize y/contraction N
  let b := max ‖kernel N false‖ ‖kernel N true‖
  let Q := (2*M+112*radiusFactor y)/widthRoot L
  let e := ‖initialOp (N:=N) (SmoothBias.rate q) (initial z)-kernel N q‖+112*radius y L
  have ha : 0≤a := div_nonneg hR hc.le
  have hb : 0≤b := (norm_nonneg _).trans (le_max_left _ _)
  have hq : ‖kernel N q‖≤b := by cases q <;> simp [b]
  have hQ : 0≤Q := div_nonneg (by positivity) hr.le
  have he : e≤Q := by
    calc
      _ ≤ 2*(M/widthRoot L)+112*radius y L := add_le_add_left (h.gram q) _
      _ = Q := by change _+112*(radiusFactor y/widthRoot L)=_; unfold Q;ring
  have ht := physical_tracking hn ho hL P h small budget q hT
  have cap : trackFactor y M/widthRoot L=Q*(1+a+initialSize y+b*a) := by
    unfold trackFactor Q a b; ring
  rw [cap]
  refine ⟨fun t ht' => (ht.1 t ht').trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right he ha).trans
      (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hb ha]) hQ)
  · filter_upwards [ht.2] with t hder ht'
    apply (hder ht').trans
    calc
      _ ≤ Q*initialSize y+‖kernel N q‖*(Q*a) := add_le_add
        (mul_le_mul_of_nonneg_right he hR)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he ha) (norm_nonneg _))
      _ ≤ Q*initialSize y+b*(Q*a) := add_le_add_right (mul_le_mul_of_nonneg_right hq (mul_nonneg hQ ha)) _
      _ ≤ Q*(1+a+initialSize y+b*a) := by nlinarith only [hQ,mul_nonneg hQ ha]

end CircleFiniteWidth.ReLUMirroredLocalization
