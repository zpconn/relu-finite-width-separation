module
public import ReLUCutoff
public import ReLURadialAtom
public import ReLUUniformTracking
public import ReLUStaticCentering
public import ReLUProjectedDrift
import all ReLUProjectedDrift
import all SmoothStaticAtom
import all ReLUTubeProbability
import all ReLURadialMajorant
import all ReLULocalization
import all ReLUMirroredLocalization
import all ReLUExperiment
import all CircleTangentDrift
import all SmoothEnergy
import all CircleInitializationConcentration
import all SmoothReadout
import all SmoothStaticTaylor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Uniform physical drift bounds after a late training time: the two
nonlinear corrections are the moving circle row and projected moving Gram. -/
public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Real MirrorParity CircleTangentDrift CircleFlowPath
open CircleFiniteWidth.ReLUExperiment CircleFiniteWidth.ReLULocalization
open CircleFiniteWidth.ReLUMirroredLocalization CircleFiniteWidth.ReLUUniformTracking
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.SmoothReadout
open CircleInitializationConcentration CircleFiniteWidth.ReLUTubeProbability
namespace CircleFiniteWidth.ReLURowTail

def rowFactor (τ : ℝ) := 3*(1+|τ|)/π
def empiricalRadius {m : ℕ} (s : State m) := (∑ j, radialMajorant (ReLUBulk.neuron s j))/(m:ℝ)

theorem radial_nonneg (p : Param) : 0 ≤ radialMajorant p := by
  unfold radialMajorant
  exact add_nonneg (sq_nonneg _) (div_nonneg (pow_nonneg (ReLUCutoff.size_nonneg _) _) (sqrt_nonneg _))

theorem empiricalRadius_nonneg {m : ℕ} (z : State m) : 0 ≤ empiricalRadius z :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => radial_nonneg _)) (Nat.cast_nonneg m)

theorem row_drift {N m : ℕ} (hN : 0 < N) (hm : 0 < m) {s v : State m} (τ : ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1) (ht : Tube ρ s v)
    {g : Fin N → Fin m → ℝ} (hg : gridGates v g)
    (hn : ∀ j, 0<hiddenRadius (ReLUBulk.neuron s j).2) :
    ‖rowOp (populationRow τ v g)-rowOp (populationRow τ s (startGates s))‖  ≤
      rowFactor τ * ρ * empiricalRadius s := by
  have hr : 0 ≤ rowFactor τ := by unfold rowFactor; positivity
  rw [←rowOp_sub]
  apply rowOp_norm hN (mul_nonneg (mul_nonneg hr hρ) (empiricalRadius_nonneg _))
  intro i
  change |meanEntry τ v v (circleInput N i) (g i)-meanEntry τ s s _ (startGates s i)|  ≤  _
  rw [ReLURadialAtom.meanEntry_eq hm,ReLURadialAtom.meanEntry_eq hm,←sub_div,←Finset.sum_sub_distrib,
    abs_div,show |(m:ℝ)|=(m:ℝ) from abs_of_nonneg (Nat.cast_nonneg m)]
  rw [empiricalRadius,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
    ReLURadialAtom.tube_bound hρ hu τ _ (grid_unit i) j ht _ _ (startGates_admissible s i j) (hg i j) (hn j))

/-- Mirroring does not alter the average of the radial envelope. -/
theorem empiricalRadius_initial {L : ℕ} (z : Sample L) :
    empiricalRadius (initial z) = CircleSmoothStatic.empirical radialMajorant z := by
  let ω := (sampleEquiv L).symm z
  let f := fun p : Atom => radialMajorant (FrozenPopulation.split p)
  have eq : empiricalRadius (initial z) = sampleAverage f (SmoothEnergy.mirror ω) := by
    rw [empiricalRadius, sampleAverage,←div_eq_inv_mul]
    rfl
  rw [eq,mirror_average]
  · have hz (i : Fin L) : FrozenPopulation.split (fun k => ω (i,k)) = z i := by
      change (sampleEquiv L ω) i = z i
      rw [MeasurableEquiv.apply_symm_apply]
    change (L:ℝ)⁻¹ * (∑ j, radialMajorant (FrozenPopulation.split (fun k => ω (j,k)))) = (L:ℝ)⁻¹*(∑ j, radialMajorant (z j))
    simp_rw [hz]
  · intro a
    simp [f,FrozenPopulation.split_apply,reflectAtom,radialMajorant,ReLUTubeProbability.size]

theorem radial_sample_mean {L : ℕ} (hL : 0<L) :
    Integrable (fun z : Sample L => empiricalRadius (initial z)) (law L) ∧
    (∫ z : Sample L, empiricalRadius (initial z) ∂law L) = ∫ p, radialMajorant p ∂gaussianParam := by
  have hi : Integrable radialMajorant gaussianParam :=
    memLp_one_iff_integrable.mp (by simpa using radialMajorant_memLp (s:=1) (by norm_num) (by norm_num))
  simp only [empiricalRadius_initial]
  exact ⟨CircleSmoothStatic.empirical_integrable gaussianParam hi,CircleSmoothStatic.empirical_mean gaussianParam hL hi⟩

/-- Positive initial hidden radius holds jointly for the physical paired array. -/
theorem hidden_ae (L : ℕ) :
    ∀ᵐ z : Sample L ∂law L, ∀ j, 0<hiddenRadius (ReLUBulk.neuron (initial z) j).2 := by
  have := nullSingletonClass_gaussianReal (μ:=0) (by norm_num : (1:NNReal)≠0)
  have base : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by rw [ae_iff]; simp
  let ω := (sampleEquiv L).symm
  have seed (i : Fin L) : ∀ᵐ z : Sample L ∂law L, ω z (i,1) ≠ 0 :=
    (sampleEquiv_law L).symm.quasiMeasurePreserving.tendsto_ae.eventually
      ((measurePreserving_eval (fun _ : Fin L × Fin 3 => gaussianReal 0 1) (i,1)).quasiMeasurePreserving.tendsto_ae.eventually base)
  filter_upwards [ae_all_iff.mpr seed] with z hz
  intro j
  have pos (x y : ℝ) (hx : x ≠ 0) : 0<hiddenRadius (x,y) := by
    unfold hiddenRadius
    apply sqrt_pos.mpr
    nlinarith [sq_pos_of_ne_zero hx,sq_nonneg y]
  refine Fin.addCases ?_ ?_ j
  · intro k; exact pos _ _ (by simpa [initial,FrozenEndpointMoment.mirrorState,SmoothEnergy.mirror,ReLUBulk.neuron,ω] using hz k)
  · intro k
    apply pos
    change (Fin.addCases _ _ (Fin.natAdd L k) : ℝ) ≠ 0
    rw [Fin.addCases_right]
    exact hz k

open CircleFiniteWidth.ReLUProjectedDrift CircleFiniteWidth.SmoothStaticAtom

/-- The expected size of the empirical full Gram/row bounds the norm of
the initial row in the static projection. -/
def atomAverage {L : ℕ} (N : ℕ) (τ : ℝ) (z : Sample L) :=
  CircleSmoothStatic.empirical (fun p => ‖SmoothStaticAtom.atom N .frozen τ p‖) z

theorem atomAverage_bounds {N L : ℕ} (hL : 0 < L) (τ : ℝ) (z : Sample L) :
    ‖initialRow (N:=N) τ (initial z)‖  ≤  atomAverage N τ z := by
  have identity := congrArg Prod.snd (empirical_live_operators (N:=N) hL τ z)
  change (empiricalAtom N .frozen τ z).2=initialRow (N:=N) τ (initial z) at identity
  rw [←identity]
  apply (norm_snd_le _).trans
  rw [empiricalAtom,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

private theorem atom_mean {N L : ℕ} (hL : 0 < L) (τ : ℝ) :
    Integrable (atomAverage (L:=L) N τ) (law L) ∧
    (∫ z : Sample L, atomAverage N τ z ∂law L) = ∫ p, ‖SmoothStaticAtom.atom N .frozen τ p‖ ∂gaussianParam := by
  have hi := ((atom_L2 (N:=N) frozen_growth τ).integrable (by norm_num)).norm
  exact ⟨CircleSmoothStatic.empirical_integrable gaussianParam hi,CircleSmoothStatic.empirical_mean gaussianParam hL hi⟩

private theorem local_point {N L : ℕ} [NeZero N] (hL : 0 < L) {y : Fin N → ℝ}
    {Z : Trajectories L} (P : Physical y Z) (q : Bool) (z : Sample L) (t : ℝ) (ht : 0 ≤ t)
    (hl : Localized y (Z q z) (SmoothBias.rate q) t (contraction N) (radius y L) (initialSize y))
    (small : radius y L  ≤  1) (hr : 0 ≤ radius y L)
    (hn : ∀ j, 0 < hiddenRadius (ReLUBulk.neuron (initial z) j).2)
    (g : Fin N → Fin (L+L) → ℝ) (hg : gridGates (Z q z t) g) :
    |defect y (SmoothBias.rate q) (initial z) (Z q z t) g|  ≤
      (rowFactor (SmoothBias.rate q)*empiricalRadius (initial z) + (112/contraction N)*atomAverage N (SmoothBias.rate q) z) *
      radius y L * initialSize y * exp (-(contraction N)*t) := by
  let τ := SmoothBias.rate q
  let c := contraction N
  let ρ := radius y L
  have hc : 0<c := contraction_pos (NeZero.pos N)
  have tt : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have tub := hl.tube t tt
  have gcap := hl.drift t tt g hg
  have inv : CircleSmoothStatic.Coercive c (initialOp τ (Z q z 0)) :=
    hl.coercivity 0 ⟨le_rfl,ht⟩ _ (startGates_admissible _)
  rw [P.initial] at tub gcap inv
  have rcap := row_drift (NeZero.pos N) (by omega) τ hr small tub hg hn
  have pcap : ‖projection (N:=N) τ (initial z)‖  ≤  atomAverage N τ z*(1/c) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (atomAverage_bounds hL τ z)
      (inv.inverse_bound hc) (norm_nonneg _) ((norm_nonneg _).trans (atomAverage_bounds hL τ z)))
  let K := rowFactor τ * empiricalRadius (initial z) + (112/c)*atomAverage N τ z
  have hF : 0 ≤ rowFactor τ := by unfold rowFactor; positivity
  have hE := empiricalRadius_nonneg (initial z)
  have hA := (norm_nonneg _).trans (atomAverage_bounds (N:=N) hL τ z)
  have pos : 0 ≤ K*ρ := by dsimp [K]; positivity
  have bound := defect_bound y τ (initial z) (Z q z t) g rcap gcap
  calc
    _  ≤  _ := bound
    _  ≤  (K*ρ)*‖gridR y (Z q z t)‖ := by
      gcongr
      have zstep := mul_le_mul_of_nonneg_right pcap (show 0 ≤ 112*ρ by positivity)
      calc
        _ ≤ rowFactor τ*ρ*empiricalRadius (initial z) + atomAverage N τ z*(1/c)*(112*ρ) :=
          add_le_add le_rfl zstep
        _ = K*ρ := by dsimp [K]; ring
    _  ≤  (K*ρ)*(initialSize y*exp (-(c*t))) := mul_le_mul_of_nonneg_left (hl.decay t tt) pos
    _ = _ := by rw [neg_mul]; ring

/-- The physical empirical radial envelope has the same uniform upper Lᵖ norm
as one Gaussian neuron for all 1 ≤ p < 2, independently of the sample size. -/
theorem empiricalRadius_Lp {s : ℝ} (hs : 1 ≤ s) (hu : s < 2) {L : ℕ} (hL : 0<L) :
    eLpNorm (fun z : Sample L => empiricalRadius (initial z)) (ENNReal.ofReal s) (law L) ≤
      eLpNorm radialMajorant (ENNReal.ofReal s) gaussianParam := by
  let p := ENNReal.ofReal s
  let f (j : Fin L) := radialMajorant ∘ (Function.eval j : Sample L → Param)
  have normEq (j : Fin L) : eLpNorm (f j) p (law L) = eLpNorm radialMajorant p gaussianParam :=
    eLpNorm_comp_measurePreserving (radialMajorant_memLp (zero_lt_one.trans_le hs) hu).aestronglyMeasurable
      (measurePreserving_eval _ j)
  have eq : (fun z : Sample L => empiricalRadius (initial z)) = (L:ℝ)⁻¹ • ∑ j, f j := by
    funext z
    rw [empiricalRadius_initial]
    simp [CircleSmoothStatic.empirical,f,Finset.sum_apply]
  rw [eq,eLpNorm_const_smul]
  have hp : 1 ≤ p := by simpa [p] using ENNReal.ofReal_le_ofReal hs
  have b := eLpNorm_sum_le (μ:=law L) (f:=f) (s:=Finset.univ) hp
  simp only [normEq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  apply (mul_le_mul_right b _).trans_eq
  rw [enorm_inv,←mul_assoc]
  have len : ‖(L:ℝ)‖ₑ=(L:ENNReal) := by simp
  rw [len,ENNReal.inv_mul_cancel (by exact_mod_cast hL.ne') (by simp),one_mul]
  positivity

/-- A samplewise measurable integrable majorant for the absolute time-tail.
Only nonzero hidden radius is needed beyond the shared initialization event;
this condition holds almost surely for all mirror partners. -/
theorem path_tail {N L : ℕ} [NeZero N] (hL : 0 < L) {y : Fin N → ℝ} {Z : Trajectories L}
    (P : Physical y Z) (q : Bool) (z : Sample L)
    (loc : ∀ t : ℝ, 0 ≤ t → Localized y (Z q z) (SmoothBias.rate q) t (contraction N) (radius y L) (initialSize y))
    (small : radius y L ≤ 1)
    (hr : ∀ j, 0 < hiddenRadius (ReLUBulk.neuron (initial z) j).2)
    (g : ℝ → Fin N → Fin (L+L) → ℝ) (rep : Represents y (SmoothBias.rate q) (Z q z) g)
    (T : ℝ) (hT : 0 ≤ T) :
    (∫ t in Ioi T, |defect y (SmoothBias.rate q) (initial z) (Z q z t) (g t)|) ≤
      (rowFactor (SmoothBias.rate q)*empiricalRadius (initial z) +
      (112/contraction N)*atomAverage N (SmoothBias.rate q) z) *
      (radius y L*initialSize y*(exp (-(contraction N)*T)/contraction N)) := by
  let c := contraction N
  let τ := SmoothBias.rate q
  let ρ := radius y L
  let K := rowFactor τ*empiricalRadius (initial z)+(112/c)*atomAverage N τ z
  have hc : 0<c := contraction_pos (NeZero.pos N)
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have hρ : 0 ≤ ρ := by dsimp [ρ,radius,radiusFactor]; positivity
  have b := integral_mono_of_nonneg (μ:=volume.restrict (Ioi T))
    (ae_of_all _ (fun t => abs_nonneg (defect y τ (initial z) (Z q z t) (g t))))
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) T).const_mul (K*ρ*initialSize y))
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,ae_restrict_of_ae rep] with t ht hg
      have ht' : 0<t := hT.trans_lt ht
      exact local_point hL P q z t ht'.le (loc t ht'.le) small hρ hr _ (hg ht').1)
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hc) T] at b
  exact b.trans_eq (by dsimp [K,c,τ,ρ]; ring)

/-- Expected absolute time-tail of the *actual* projected defect for every
Clarke selection and every representing gate field. Scaled by the complete tube
radius (a fixed multiple of m^{-1/2}), uniformly in width and T. -/
theorem expected_tail {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (y : Fin N → ℝ) (q : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℕ in atTop, ∀ Z : Trajectories L, Physical y Z →
      ∀ (g : Sample L → ℝ → Fin N → Fin (L+L) → ℝ),
      (∀ z ∈ typicalSet y L, Represents y (SmoothBias.rate q) (Z q z) (g z)) →
      ∀ T : ℝ, 0 ≤ T →
        (∫ z in typicalSet y L, ∫ t in Ioi T, |defect y (SmoothBias.rate q) (initial z) (Z q z t) (g z t)|
            ∂volume ∂law L)  ≤  C*radius y L*exp (-(contraction N)*T) := by
  let c := contraction N
  let τ := SmoothBias.rate q
  let H := rowFactor τ*(∫ p, radialMajorant p ∂gaussianParam) + (112/c)*(∫ p, ‖SmoothStaticAtom.atom N .frozen τ p‖ ∂gaussianParam)
  have hc : 0<c := contraction_pos (NeZero.pos N)
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have hF : 0 ≤ rowFactor τ := by unfold rowFactor; positivity
  have hH : 0 ≤ H := add_nonneg (mul_nonneg hF (integral_nonneg radial_nonneg))
    (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
  refine ⟨H*initialSize y/c,by positivity,?_⟩
  have scale : Tendsto (radius y) atTop (nhds 0) := tendsto_const_nhds.div_atTop widthRoot_infty
  filter_upwards [typical_localization hn ho y,eventually_gt_atTop (0:ℕ),scale.eventually_le_const (by norm_num : (0:ℝ)<1)] with L hloc hL small
  intro Z P g rep T hT
  let ρ := radius y L
  have hρ : 0 ≤ ρ := by dsimp [ρ,radius,radiusFactor]; positivity
  let K := fun z : Sample L => rowFactor τ*empiricalRadius (initial z)+(112/c)*atomAverage N τ z
  have kpos (z : Sample L) : 0 ≤ K z :=
    add_nonneg (mul_nonneg hF (empiricalRadius_nonneg _))
      (mul_nonneg (by positivity) ((norm_nonneg _).trans (atomAverage_bounds hL τ z)))
  have A := atom_mean (N:=N) hL τ
  have R := radial_sample_mean hL
  have ki : Integrable K (law L) := (R.1.const_mul _).add (A.1.const_mul _)
  have meanK : (∫ z, K z ∂law L) = H := by
    dsimp [K,H]
    rw [integral_add (R.1.const_mul _) (A.1.const_mul _),integral_const_mul,integral_const_mul,R.2,A.2]
  let drop := ρ*initialSize y*(exp (-c*T)/c)
  have dpos : 0 ≤ drop := by dsimp [drop]; positivity
  have est : ∀ᵐ z ∂(law L).restrict (typicalSet y L),
      (∫ t in Ioi T, |defect y τ (initial z) (Z q z t) (g z t)|)  ≤  K z*drop := by
    filter_upwards [ae_restrict_mem (typicalSet_measurable y hL),ae_restrict_of_ae (hidden_ae L)] with z hz hr
    exact path_tail hL P q z (hloc Z P z hz q) small hr (g z) (rep z hz) T hT
  have bound := integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun t =>
    abs_nonneg (defect y τ (initial z) (Z q z t) (g z t))) ((ki.mul_const drop).restrict) est
  have cap := integral_mono_measure (μ:= (law L).restrict (typicalSet y L)) (ν:=law L)
    Measure.restrict_le_self (ae_of_all _ fun z => mul_nonneg (kpos z) dpos) (ki.mul_const drop)
  apply (bound.trans cap).trans_eq
  rw [integral_mul_const,meanK]
  dsimp [drop]
  ring

/-- Directly in the normalization of the endpoint theorem. -/
theorem expected_tail_scaled {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (y : Fin N → ℝ) (q : Bool) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ L : ℕ in atTop, ∀ Z : Trajectories L, Physical y Z →
      ∀ (g : Sample L → ℝ → Fin N → Fin (L+L) → ℝ),
      (∀ z ∈ typicalSet y L, Represents y (SmoothBias.rate q) (Z q z) (g z)) →
      ∀ T : ℝ, 0≤T →
        sqrt (2*(L:ℝ))*(∫ z in typicalSet y L, ∫ t in Ioi T, |defect y (SmoothBias.rate q) (initial z) (Z q z t) (g z t)|
            ∂volume ∂law L) ≤ C*exp (-(contraction N)*T) := by
  obtain ⟨H,hH,est⟩ := expected_tail hn ho y q
  have hc := contraction_pos (NeZero.pos N)
  have hi : 0 ≤ initialSize y := norm_nonneg _
  have hr : 0 ≤ radiusFactor y := by unfold radiusFactor; positivity
  refine ⟨H*radiusFactor y,mul_nonneg hH hr,?_⟩
  filter_upwards [est,eventually_gt_atTop (0:ℕ)] with L h hL
  intro Z P g rep T hT
  apply (mul_le_mul_of_nonneg_left (h Z P g rep T hT) (sqrt_nonneg _)).trans_eq
  have d : sqrt (2*(L:ℝ)) ≠ 0 := by positivity
  rw [radius,Nat.cast_add,←two_mul]
  field_simp

end CircleFiniteWidth.ReLURowTail
