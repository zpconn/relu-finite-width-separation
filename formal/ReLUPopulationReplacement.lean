module
public import ReLURowTail
import all ReLURowTail
import all ReLULocalizationEvent
import all ReLUProjectedDrift
import all ReLUUniformTracking
import all ReLUMirroredLocalization
import all ReLULocalization
import all ReLUExperiment
import all CircleInitializationConcentration
import all CircleTangentDrift
import all SmoothEnergy
import all SmoothReadout
import Mathlib.Tactic

/-! Replacing the empirical projection and actual residual in the signed
moving-kernel defect on a fixed training horizon. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set CircleFlowPath CircleTangentDrift CircleInitializationConcentration
open CircleFiniteWidth.ReLUExperiment CircleFiniteWidth.ReLUProjectedDrift
open CircleFiniteWidth.ReLULocalization CircleFiniteWidth.ReLUMirroredLocalization
open CircleFiniteWidth.ReLUUniformTracking CircleFiniteWidth.ReLUTubeProbability
open CircleFiniteWidth.ReLURowTail CircleFiniteWidth.SmoothReadout
namespace CircleFiniteWidth.ReLUPopulationReplacement
open scoped Topology

def populationRowOp (N : ℕ) (τ : ℝ) := rowOp (fun _ : Fin N => CircleSpectrum.k0 τ)
def populationProjection (N : ℕ) [NeZero N] (q : Bool) :=
  (populationRowOp N (SmoothBias.rate q)).comp (kernel N q).inverse

/-- The population projection acts by the constant row with exactly the
released ratio of the circle mean mode to the discrete grid mean mode. -/
theorem projection_uniform (n : ℕ) (hn : 3≤n+1) (ho : Odd (n+1)) (q : Bool) :
    populationProjection (n+1) q = rowOp (fun _ => CircleSpectrum.weight (SmoothBias.rate q) n) := by
  let τ := SmoothBias.rate q
  have h0 : 1/2 ≤ τ := by cases q <;> norm_num [τ,SmoothBias.rate]
  have h1 : τ ≤ 2 := by cases q <;> norm_num [τ,SmoothBias.rate]
  have hg : CircleSmoothStatic.Coercive (2*contraction (n+1)) (kernel (n+1) q) := kernel_coercive hn ho q
  have inv := hg.invertible (mul_pos two_pos (contraction_pos (Nat.succ_pos n)))
  unfold populationProjection populationRowOp
  rw [CircleGridSpectrum.population_row_factorization n hn ho τ h0 h1]
  ext v
  change rowOp (fun _ : Fin (n+1) => CircleSpectrum.weight τ n) ((kernel (n+1) q) ((kernel (n+1) q).inverse v)) = _
  rw [←inv.inverse_apply_eq.mp rfl]

theorem mirror_initial_row {N L : ℕ} (hL : 0<L) (τ : ℝ) (ω : CircleEscapeBridge.Seed L) :
    populationRow (N:=N) τ (SmoothEnergy.mirror ω) (startGates (SmoothEnergy.mirror ω)) =
      populationRow τ ω (startGates ω) := by
  funext i
  unfold populationRow meanEntry angleEntry
  apply integral_congr_ae
  filter_upwards with t
  unfold startGates
  rw [weightedAtom_initial (by omega),weightedAtom_initial hL,mirror_average]
  intro z; simp [reflectAtom,weightedAtom]

theorem typical_row_close {N L : ℕ} [NeZero N] (hL : 0<L) {ρ u : ℝ} (hu : 0 ≤ u)
    {z : Sample L} (h : z ∈ sampleGood N L ρ u) (q : Bool) :
    ‖initialRow (N:=N) (SmoothBias.rate q) (initial z) - populationRowOp N (SmoothBias.rate q)‖  ≤  2*u := by
  rw [initialRow,populationRowOp,mirror_initial_row hL,←rowOp_sub]
  exact rowOp_norm (NeZero.pos N) (by positivity) (h.1 q).mean

private theorem resolvent_row {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (q q₀ : V →L[ℝ] ℝ) (A B : V →L[ℝ] V) (a : A.IsInvertible) (b : B.IsInvertible) :
    (q₀.comp B.inverse) - (q.comp A.inverse) =
    ((q₀-q) - (q.comp A.inverse).comp (B-A)).comp B.inverse := by
  ext v
  have idB : B (B.inverse v)=v := (b.inverse_apply_eq.mp rfl).symm
  have idA : A.inverse (A (B.inverse v))=B.inverse v := a.inverse_apply_eq.mpr rfl
  simp only [ContinuousLinearMap.comp_apply,sub_apply,map_sub,idB,idA]
  abel

/-- The simultaneous event controls the empirical row at the same rate as
the Gram. No independence between its error and the moving gates is needed. -/
theorem projection_close {N L : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (hL : 0<L) {y : Fin N → ℝ}
    {z : Sample L} {u : ℝ} (hu : 0 ≤ u) (hz : z ∈ sampleGood N L (radius y L) u)
    (small : 2*u  ≤  contraction N) (q : Bool) :
    ‖projection (N:=N) (SmoothBias.rate q) (initial z) - populationProjection N q‖  ≤
      2*u*(1+‖populationProjection N q‖)/contraction N := by
  let τ := SmoothBias.rate q
  let c := contraction N
  let K := kernel N q
  let B := initialOp (N:=N) τ (initial z)
  let p := populationProjection N q
  have hc : 0<c := contraction_pos (NeZero.pos N)
  have gram : ‖B-K‖ ≤ 2*u := (seed_bounds hL y hu hz).gram q
  have row := typical_row_close hL hu hz q
  have g : CircleSmoothStatic.Coercive (2*c) K := kernel_coercive hn ho q
  have cB : CircleSmoothStatic.Coercive c B := fun v =>
    (mul_le_mul_of_nonneg_right (by linarith : c  ≤  2*c-2*u) (sq_nonneg _)).trans (CircleSmoothStatic.coercive_of_close g gram v)
  let Q := populationRowOp N τ
  let q₀ := initialRow (N:=N) τ (initial z)
  change ‖q₀.comp B.inverse - Q.comp K.inverse‖  ≤  2*u*(1+‖p‖)/c
  rw [resolvent_row _ _ _ _ (g.invertible (by positivity)) (cB.invertible hc)]
  change ‖((q₀-Q)-p.comp (B-K)).comp B.inverse‖  ≤  _
  have d := (p.opNorm_comp_le (B-K)).trans (mul_le_mul_of_nonneg_left gram (norm_nonneg _))
  have b := (norm_sub_le (q₀-Q) (p.comp (B-K))).trans (add_le_add row d)
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply (mul_le_mul b (cB.inverse_bound hc) (norm_nonneg _) (by positivity)).trans_eq
  ring

/-- The surviving physical drift uses exactly the same moving row/Gram
and gate field. Only the multiplying projection and residual are deterministic. -/
def populationDefect {N m : ℕ} [NeZero N] (y : Fin N → ℝ) (q : Bool) (s v : State m) (t : ℝ)
    (g : Fin N → Fin m → ℝ) :=
  let τ := SmoothBias.rate q
  let r := reference (kernel N q) (rmsCoordinates (-y)) t
  (rowOp (populationRow τ v g)-initialRow (N:=N) τ s) r -
    populationProjection N q ((gramOp (gridGram τ v g)-initialOp (N:=N) τ s) r)

private theorem difference_bound {N : ℕ} (q p p₀ : Grid N →L[ℝ] ℝ) (A : Op N) (r f : Grid N) :
    |(q r-p₀ (A r))-(q f-p (A f))|  ≤  (‖q‖+‖p‖*‖A‖)*‖r-f‖+‖p₀-p‖*‖A‖*‖r‖ := by
  have alg : (q r-p₀ (A r))-(q f-p (A f)) = (q-p.comp A) (r-f) - (p₀-p) (A r) := by
    simp only [sub_apply,ContinuousLinearMap.comp_apply,map_sub]; ring
  rw [alg]
  apply (abs_sub _ _).trans
  apply add_le_add
  · exact ((q-p.comp A).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add le_rfl (p.opNorm_comp_le A))) (norm_nonneg _))
  · calc
      |(p₀-p) (A r)|  ≤  ‖p₀-p‖*‖A r‖ := (p₀-p).le_opNorm (A r)
      _  ≤  ‖p₀-p‖*(‖A‖*‖r‖) := mul_le_mul_of_nonneg_left (A.le_opNorm r) (norm_nonneg _)
      _ = _ := by ring

private def trackingRadius {N : ℕ} (y : Fin N → ℝ) (L : ℕ) :=
  2*(1/√(widthRoot L))+112*radius y L

private theorem local_difference {N L : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (hL : 0<L)
    {y : Fin N → ℝ} {Z : Trajectories L} (P : Physical y Z) (q : Bool) (z : Sample L) (hz : z∈typicalSet y L)
    (small : radius y L ≤ 1) (budget : trackingRadius y L ≤ contraction N)
    (nz : ∀ j, 0<hiddenRadius (ReLUBulk.neuron (initial z) j).2)
    (t : ℝ) (ht : 0 ≤ t) (g : Fin N → Fin (L+L) → ℝ) (hg : gridGates (Z q z t) g) :
    |defect y (SmoothBias.rate q) (initial z) (Z q z t) g-populationDefect y q (initial z) (Z q z t) t g|  ≤
      (rowFactor (SmoothBias.rate q)*empiricalRadius (initial z)+112*(1+2*‖populationProjection N q‖)) *
      (radius y L*trackingRadius y L*(initialSize y/contraction N)) := by
  let u := 1/√(widthRoot L)
  let e := trackingRadius y L
  let τ := SmoothBias.rate q
  let c := contraction N
  let ρ := radius y L
  let R := initialSize y
  let p := populationProjection N q
  let K := kernel N q
  let z₀ := initial z
  let v := Z q z t
  let r := gridR y v
  let f := reference K (rmsCoordinates (-y)) t
  let Q := rowOp (populationRow τ v g)-initialRow (N:=N) τ z₀
  let A := gramOp (gridGram τ v g)-initialOp (N:=N) τ z₀
  have hc : 0<c := contraction_pos (NeZero.pos N)
  have hR : 0 ≤ R := norm_nonneg _
  have hρ : 0 ≤ ρ := by dsimp [ρ,radius,radiusFactor]; positivity
  have hu : 0 ≤ u := by positivity
  have hF : 0 ≤ rowFactor τ := by unfold rowFactor; positivity
  have hE := empiricalRadius_nonneg z₀
  have he : 0 ≤ e := by change 0 ≤ 2*u+112*ρ; positivity
  have se : 2*u ≤ e := by change _ ≤ 2*u+112*ρ; linarith
  have cert := seed_bounds hL y hu hz
  have loc := physical_localize hn ho hL P cert small budget q ht
  have tt : t∈Icc 0 t := ⟨ht,le_rfl⟩
  have tub := loc.tube t tt
  have gd := loc.drift t tt g hg
  rw [P.initial] at tub gd
  have wd : ‖Q‖  ≤  rowFactor τ*ρ*empiricalRadius z₀ := row_drift (NeZero.pos N) (by omega) τ hρ small tub hg nz
  have ad : ‖A‖ ≤ 112*ρ := gd
  have pd := (projection_close hn ho hL hu hz (se.trans budget) q).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right se (by positivity : 0 ≤ 1+‖p‖)) hc.le)
  have track := (physical_tracking hn ho hL P cert small budget q ht).1 t tt
  have rf : ‖r-f‖  ≤  e*(R/c) := track.trans (mul_le_mul_of_nonneg_right
    (add_le_add (cert.gram q) le_rfl) (div_nonneg hR hc.le))
  have rr : ‖r‖ ≤ R := (loc.decay t tt).trans (mul_le_of_le_one_right hR
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le ht))))
  have a := difference_bound Q p (projection (N:=N) τ z₀) A r f
  change _ ≤ _ at a
  have b := mul_le_mul (add_le_add wd (mul_le_mul_of_nonneg_left ad (norm_nonneg p))) rf
    (norm_nonneg _) (by positivity : 0 ≤  rowFactor τ*ρ*empiricalRadius z₀+‖p‖*(112*ρ))
  have d := mul_le_mul (mul_le_mul pd ad (norm_nonneg _) (by positivity : 0 ≤ e*(1+‖p‖)/c)) rr
    (norm_nonneg _) (by positivity : 0 ≤ e*(1+‖p‖)/c*(112*ρ))
  apply (a.trans (add_le_add b d)).trans_eq
  change _ = (rowFactor τ*empiricalRadius z₀+112*(1+2*‖p‖))*(ρ*e*(R/c))
  ring

/-- L¹ replacement in the scaled physical defect on every fixed observation
window. The estimate is uniform in the measurable Clarke selection and needs
no independence between the gate field, Gram, population row, or residual. -/
theorem expected_replacement {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (y : Fin N → ℝ)
    (q : Bool) (T : ℝ) (hT : 0 ≤ T) (Z : (L : ℕ) → Trajectories L) (P : ∀ L, Physical y (Z L))
    (g : (L : ℕ) → Sample L → ℝ → Fin N → Fin (L+L) → ℝ)
    (rep : ∀ L z, z ∈ typicalSet y L → Represents y (SmoothBias.rate q) (Z L q z) (g L z)) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*(∫ z in typicalSet y L, ∫ t in Ioc 0 T,
      |defect y (SmoothBias.rate q) (initial z) (Z L q z t) (g L z t) -
        populationDefect y q (initial z) (Z L q z t) t (g L z t)| ∂volume ∂law L))
      atTop (𝓝 0) := by
  let c := contraction N
  let R := initialSize y
  let A := radiusFactor y
  let τ := SmoothBias.rate q
  let p := populationProjection N q
  let H := rowFactor τ * (∫ z, radialMajorant z ∂SmoothCoercivity.gaussianParam) + 112*(1+2*‖p‖)
  have hc : 0<c := contraction_pos (NeZero.pos N)
  have hR : 0 ≤ R := norm_nonneg _
  have hA : 0 ≤ A := by dsimp [A,radiusFactor]; positivity
  have hr : Tendsto (radius y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop widthRoot_infty
  have hu : Tendsto (fun L => 1/√(widthRoot L)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp widthRoot_infty)
  have he : Tendsto (trackingRadius y) atTop (𝓝 0) := by
    change Tendsto (fun L : ℕ => 2*(1/√(widthRoot L))+112*radius y L) atTop (𝓝 0)
    simpa only [mul_zero,add_zero] using (hu.const_mul 2).add (hr.const_mul 112)
  have upper := he.const_mul (H*T*A*(R/c))
  rw [mul_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun L => mul_nonneg (sqrt_nonneg _) (integral_nonneg fun _ =>
      integral_nonneg fun _ => abs_nonneg _)
  filter_upwards [eventually_gt_atTop (0:ℕ),hr.eventually_le_const (by norm_num : (0:ℝ)<1),
    he.eventually_le_const hc] with L hL small budget
  let ρ := radius y L
  let E := trackingRadius y L
  let J := fun z : Sample L => rowFactor τ*empiricalRadius (initial z)+112*(1+2*‖p‖)
  have hρ : 0 ≤ ρ := by dsimp [ρ,radius]; positivity
  have hE : 0 ≤ E := by dsimp [E,trackingRadius]; positivity
  have rf : 0 ≤ rowFactor τ := by unfold rowFactor; positivity
  have mathJ (z : Sample L) : 0 ≤ J z := by
    dsimp [J]; have h := empiricalRadius_nonneg (initial z); positivity
  have mm := radial_sample_mean hL
  have ji : Integrable J (law L) := (mm.1.const_mul _).add (integrable_const _)
  have mean : (∫ z, J z ∂law L)=H := by
    dsimp [J,H]
    rw [integral_add (mm.1.const_mul _) (integrable_const _),integral_const_mul,mm.2,integral_const]
    simp
  let v := ρ*E*(R/c)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have point : ∀ᵐ z ∂(law L).restrict (typicalSet y L),
      (∫ t in Ioc 0 T, |defect y τ (initial z) (Z L q z t) (g L z t) - populationDefect y q (initial z) (Z L q z t) t (g L z t)|)  ≤  J z*(T*v) := by
    filter_upwards [ae_restrict_mem (typicalSet_measurable y hL),ae_restrict_of_ae (hidden_ae L)] with z hz nz
    have est := integral_mono_of_nonneg (μ:=volume.restrict (Ioc 0 T))
      (ae_of_all _ (fun t => abs_nonneg (defect y τ (initial z) (Z L q z t) (g L z t) -
        populationDefect y q (initial z) (Z L q z t) t (g L z t))))
      (integrable_const (J z*v)) (by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,ae_restrict_of_ae (rep L z hz)] with t ht hg
        exact local_difference hn ho hL (P L) q z hz small budget nz t ht.1.le _ (hg ht.1).1)
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hT,sub_zero,smul_eq_mul] at est
    exact est.trans_eq (by ring)
  have b := integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun t =>
    abs_nonneg (defect y τ (initial z) (Z L q z t) (g L z t) -
      populationDefect y q (initial z) (Z L q z t) t (g L z t))) ((ji.mul_const (T*v)).restrict) point
  have cap := integral_mono_measure (μ:=(law L).restrict (typicalSet y L)) (ν:=law L) Measure.restrict_le_self
    (ae_of_all _ fun z => mul_nonneg (mathJ z) (mul_nonneg hT hv)) (ji.mul_const (T*v))
  have m := b.trans cap
  rw [integral_mul_const,mean] at m
  apply (mul_le_mul_of_nonneg_left m (sqrt_nonneg _)).trans_eq
  have d : sqrt (2*(L:ℝ)) ≠ 0 := by positivity
  dsimp only [v,ρ,radius,A,E]
  rw [Nat.cast_add,←two_mul]
  field_simp

end CircleFiniteWidth.ReLUPopulationReplacement
