module
public import ReLUPreReleaseReduction
public import ReLUPreReleaseScoreMeasurable
public import ReLUPreReleaseScoreBounds
public import ReLUTypicalResidual
public import ReLUDriftReduction
public import ReLUSplitEvent
import all ReLUPreRelease
import all ReLUPreReleaseScoreBounds
import all ReLUDriftReduction
import all CircleTangentDrift
import all CircleFlowPath
import Mathlib.Tactic

/-! Finite-time comparison of the actual antisymmetric source with the signed
sum of individual face observations. -/
@[expose] public section
noncomputable section
open Classical Real MeasureTheory Set Filter CircleFlowPath CircleTangentDrift MirrorParity
open scoped Topology
namespace CircleFiniteWidth.ReLUPreReleaseReduction
open ReLUPreRelease ReLUPreReleaseFaces ReLUExperiment ReLUMirroredLocalization ReLULocalization
open ReLUFaceSamples ReLUBulkExpectation ReLUGridExpansion ReLUGridMean ReLUUniformTracking
open ReLUProjectedDrift
private theorem time_nonneg : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le

def retainedOp {L : ℕ} (z : Sample L) (g : Fin 3→Fin (L+L)→ℝ) : ReLULocalization.Op 3 :=
  gramOp (fun i j => retainedEntry i j (1/2) (radius target L) (initial z) g)

theorem score_integration {L : ℕ} (z : Sample L)
    {G : Sample L × ℝ → Fin 3 → Fin (L+L) → ℝ} (mG : Measurable G)
    (hg : ∀ᵐ t : ℝ, 0<t → ∀ k l, |G (z,t) k l|≤1) :
    IntervalIntegrable (fun t => W t*proj (retainedOp z (G (z,t)) (modeState (1/2) t))) volume 0 T ∧
    (∫ t in 0..T,W t*proj (retainedOp z (G (z,t)) (modeState (1/2) t))) =
       scoreSum z (fun t => G (z,t)) := by
  let F := fun (j : Fin L) (i : Fin 3) (d : Bool) (t : ℝ) => W t*scoreDensity i d z j (G (z,t)) t
  have hi (j i d) : IntervalIntegrable (F j i d) volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le time_nonneg).2
    have hw : Continuous W := by unfold W;fun_prop
    apply (integrable_const (μ:=volume.restrict (Ioc 0 T)) (8:ℝ)).mono'
      ((hw.measurable.mul ((score_density_measurable i d j mG).comp measurable_prodMk_left)).aestronglyMeasurable)
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [hg] with t h ht
    change ‖W t*scoreDensity i d z j (G (z,t)) t‖≤8
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (W_bound ht.2) (score_density_bound i d z j _ (h ht.1) ht.1.le) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let c := fun j : Fin L => ((1/2:ℝ)/2)*(z j).1^2
  have eq (t : ℝ) : W t*proj (retainedOp z (G (z,t)) (modeState (1/2) t)) =
      (L:ℝ)⁻¹ * ∑ j,c j*∑ i,∑ d,F j i d t := by
    rw [show proj (retainedOp z (G (z,t)) (modeState (1/2) t))=_ from retained_projection z (G (z,t)) t]
    simp only [F,c,Finset.mul_sum];ring_nf
  have hid j i : IntervalIntegrable (fun t => ∑ d,F j i d t) volume 0 T := IntervalIntegrable.sum Finset.univ (fun d _ => hi j i d)
  have hij j : IntervalIntegrable (fun t => ∑ i,∑ d,F j i d t) volume 0 T := IntervalIntegrable.sum Finset.univ (fun i _ => hid j i)
  have hic j : IntervalIntegrable (fun t => c j*∑ i,∑ d,F j i d t) volume 0 T := (hij j).const_mul _
  simp_rw [eq]
  refine ⟨?_,?_⟩
  · simpa only [Finset.sum_apply] using (IntervalIntegrable.sum Finset.univ (fun j _ => hic j)).const_mul ((L:ℝ)⁻¹)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun j _ => hic j)]
  simp_rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun i _ => hid _ i),
    intervalIntegral.integral_finsetSum (fun d _ => hi _ _ d)]
  rfl

private theorem moving_integrable {L : ℕ} (Z : Trajectories L) (P : Physical target Z) (z : Sample L) :
    IntervalIntegrable (fun t => W t * moving (initialOp (N:=3) (1/2) (initial z))
      (fun s => gridR target (Z false z s)) t) volume 0 T := by
  let A := initialOp (N:=3) (1/2) (initial z)
  let r := fun t => gridR target (Z false z t)
  have F := P.flow false z T time_nonneg
  have ac : AbsolutelyContinuousOnInterval r 0 T := grid_ac F
  have diff : ∀ᵐ t : ℝ, t ∈ uIcc 0 T → DifferentiableAt ℝ r t := by
    filter_upwards [grid_ode F] with t d hm
    obtain ⟨_,_,dr⟩ := d hm;exact dr.differentiableAt
  have h := (derivative_projected ac diff).add
    (proj.continuous.comp_continuousOn (A.continuous.comp_continuousOn ac.continuousOn)).intervalIntegrable
  have cw : Continuous W := by unfold W;fun_prop
  simpa only [moving,map_add,Function.comp_apply] using h.continuousOn_mul cw.continuousOn

theorem point_error {L : ℕ} (z : Sample L) (p : State (L+L)) (g : Fin 3→Fin (L+L)→ℝ)
    (u f : ReLULocalization.Grid 3) {e v k : ℝ} (he : 0≤e)
    (hcap : ∀ i j,|gridError i j (1/2) (radius target L) (initial z) p g|≤e)
    (hdr : ‖gramOp (gridGram (1/2) p g)-initialOp (N:=3) (1/2) (initial z)‖≤112*radius target L)
    (htr : ‖u-f‖≤v) (hf : ‖f‖≤k) :
    |-proj ((gramOp (gridGram (1/2) p g)-initialOp (N:=3) (1/2) (initial z)) u)+proj (retainedOp z g f)| ≤
      ‖proj‖*((112*radius target L)*v+e*k) := by
  let B := gramOp (gridGram (1/2) p g)-initialOp (N:=3) (1/2) (initial z)
  let R := retainedOp z g
  have op : ‖B-R‖≤e := by
    let K : Matrix (Fin 3) (Fin 3) ℝ := fun i j => retainedEntry i j (1/2) (radius target L) (initial z) g
    change ‖(gramOp _-gramOp _)-gramOp K‖≤e
    rw [←gramOp_sub,←gramOp_sub]
    exact gramOp_norm (by decide) he hcap
  have eq : -proj (B u)+proj (R f) = -proj (B (u-f))+-proj ((B-R) f) := by
    simp only [map_sub,sub_apply];abel
  rw [eq]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg,abs_neg,mul_add]
  apply add_le_add
  · exact (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((B.le_opNorm _).trans
      (mul_le_mul hdr htr (norm_nonneg _) ((norm_nonneg _).trans hdr))) (norm_nonneg _))
  · exact (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left (((B-R).le_opNorm _).trans
      (mul_le_mul op hf (norm_nonneg _) he)) (norm_nonneg _))


theorem seedwise_bound {L : ℕ} (hL : 0<L) (Z : Trajectories L) (P : Physical target Z)
    (z : Sample L) {G : Sample L×ℝ→Fin 3→Fin (L+L)→ℝ} (mG : Measurable G)
    (rep : Represents target (1/2) (Z false z) (fun t => G (z,t)))
    {e k : ℝ} (he : 0≤e)
    (cap : ∀ t∈Icc 0 T,∀ g : Fin 3→Fin (L+L)→ℝ,gridGates (Z false z t) g → ∀ i j,
      |gridError i j (1/2) (radius target L) (initial z) (Z false z t) g|≤e)
    (loc : Localized target (Z false z) (1/2) T (contraction 3) (radius target L) (initialSize target))
    (track : ∀ t∈Icc 0 T,‖gridR target (Z false z t)-modeState (1/2) t‖≤ReLUSplitEvent.residualError L)
    (modes : ∀ t∈Icc 0 T,‖modeState (1/2) t‖≤k) :
    |dynamicTerm z Z false T+scoreSum z (fun t => G (z,t))| ≤
      (‖proj‖*(112*radius target L*ReLUSplitEvent.residualError L+e*k))*T := by
  have h := score_integration z mG (by
    filter_upwards [rep] with t ht pos i j
    have g := (ht pos).1 i j
    rw [abs_of_nonneg g.1];exact g.2.1)
  rw [←h.2]
  let v := fun t => gridR target (Z false z t)
  let A₀ := initialOp (N:=3) (1/2) (initial z)
  change |(∫ t in 0..T,W t*moving A₀ v t)+(∫ t in 0..T,_)|≤_
  rw [←intervalIntegral.integral_add (moving_integrable Z P z) h.1]
  have d := joint_derivative (by omega : 0<L+L) (P.flow false z T time_nonneg)
  have bound : ∀ᵐ t : ℝ,t∈uIoc 0 T →
      ‖W t*moving A₀ v t+W t*proj (retainedOp z (G (z,t)) (modeState (1/2) t))‖≤
        ‖proj‖*(112*radius target L*ReLUSplitEvent.residualError L+e*k) := by
    filter_upwards [d,rep] with t dt ht mem
    have j := uIoc_subset_uIcc mem
    rw [uIoc_of_le time_nonneg] at mem
    have ic : t∈Icc 0 T := ⟨mem.1.le,mem.2⟩
    have cg := ht mem.1
    have vel := (dt j _ cg).1.deriv
    let A := gramOp (gridGram (1/2) (Z false z t) (G (z,t)))
    have eq : moving A₀ v t = -proj ((A-A₀) (v t)) := by
      unfold moving
      change deriv v t = -(A (v t)) at vel
      rw [vel];simp only [map_add,map_neg,sub_apply,map_sub];abel
    have drift := loc.drift t ic _ cg.1
    rw [P.initial] at drift
    rw [←mul_add,Real.norm_eq_abs,abs_mul,eq]
    exact (mul_le_mul_of_nonneg_right (W_bound mem.2) (abs_nonneg _)).trans ((one_mul _).le.trans
      (point_error z _ _ (v t) _ he (cap t ic _ cg.1) drift (track t ic) (modes t ic)))
  simpa only [sub_zero,abs_of_nonneg time_nonneg,Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae bound


/-- Under the original Gaussian product law, the scaled difference between the
physical moving term and the negative retained face response vanishes in
outer probability, for every jointly Borel selection of representing gates. -/
theorem moving_probability (Z : (L : ℕ)→Trajectories L) (P : ∀ L,Physical target (Z L))
    (G : (L : ℕ)→Sample L×ℝ→Fin 3→Fin (L+L)→ℝ) (mG : ∀ L,Measurable (G L))
    (rep : ∀ L z,Represents target (1/2) (Z L false z) (fun t => G L (z,t)))
    {δ : ℝ} (hδ : 0<δ) :
    Tendsto (fun L => (law L).real {z | δ < |widthRoot L*(dynamicTerm z (Z L) false T+
      scoreSum z (fun t => G L (z,t)))|}) atTop (𝓝 0) := by
  let R := radiusFactor target
  let C := ‖proj‖*T
  have hC : 0≤C := mul_nonneg (norm_nonneg _) time_nonneg
  have hR : 0≤R := by
    unfold R radiusFactor
    exact div_nonneg (by have := norm_nonneg (rmsCoordinates (-target));unfold initialSize;positivity)
      (contraction_pos (by decide : 0<3)).le
  have mc : Continuous (modeState (1/2)) :=
    (show Differentiable ℝ (modeState (1/2)) from fun t => (modeState_deriv false t).differentiableAt).continuous
  obtain ⟨K,mode⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 T) mc.continuousOn
  have hK : 0≤K := (norm_nonneg _).trans (mode 0 ⟨le_rfl,time_nonneg⟩)
  obtain ⟨D,hD,cap⟩ := prefix_majorant (by decide : 3≤3) (by decide) 1 T time_nonneg false
  rw [ReLUSplitEvent.target_eq] at cap
  let bound := fun L => C*(112*R*ReLUSplitEvent.residualError L+D*K/widthRoot L)
  have b0 : Tendsto bound atTop (𝓝 0) := by
    have v : Tendsto (fun L => D*K/widthRoot L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop widthRoot_infty
    simpa only [mul_zero,add_zero] using (((ReLUSplitEvent.error_zero.const_mul (112*R)).add v).const_mul C)
  have lim := (ReLUSplitEvent.typical_failure_zero target).add (b0.div_const δ)
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ (by simpa using lim)
  filter_upwards [eventually_gt_atTop (0:ℕ),cap,typical_localization (by decide : 3≤3) (by decide) target,
    ReLUSplitEvent.typical_tracking] with L hL c lo tr
  obtain ⟨e,he,ie,av,_,controls⟩ := c
  have root := widthRoot_pos hL
  let f := fun z : Sample L => C*(112*R*ReLUSplitEvent.residualError L+(widthRoot L*e z)*K)
  have nf (z) : 0≤f z := mul_nonneg hC (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hR) (ReLUSplitEvent.error_nn _))
    (mul_nonneg (mul_nonneg root.le (he z)) hK))
  have fi : Integrable f (law L) := ((integrable_const _).add
    ((ie.const_mul (widthRoot L)).mul_const K)).const_mul C
  have kick : ReLUTubeMeasure.physicalScale L=1/widthRoot L := by
    simp [ReLUTubeMeasure.physicalScale,widthRoot,Nat.cast_add,two_mul,one_div]
  have bar : (∫ z,f z ∂law L)≤bound L := by
    unfold f bound
    rw [integral_const_mul,integral_add (integrable_const _) ((ie.const_mul (widthRoot L)).mul_const K),
      integral_const,integral_mul_const,integral_const_mul]
    simp only [probReal_univ,one_smul]
    apply mul_le_mul_of_nonneg_left _ hC
    apply add_le_add_right
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left av root.le) hK).trans_eq
    rw [kick]
    field_simp
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nf) fi δ
  have prob : (law L).real {z | δ≤f z} ≤ bound L/δ :=
    (le_div_iff₀ hδ).mpr (by rw [mul_comm];exact mark.trans bar)
  apply (measureReal_mono (μ:=law L) (s₂:=(typicalSet target L)ᶜ ∪ {z | δ≤f z}) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl prob))
  intro z hz
  by_cases good : z∈typicalSet target L
  · apply Or.inr
    have eb := seedwise_bound hL (Z L) (P L) z (mG L) (rep L z) (he z)
      (controls (Z L) (P L) z good) (lo _ (P L) z good false T time_nonneg)
      (tr _ (P L) z good T time_nonneg).1 mode
    change δ≤f z
    apply hz.le.trans
    rw [abs_mul,abs_of_pos root]
    apply (mul_le_mul_of_nonneg_left eb root.le).trans_eq
    rw [show radius target L = R/widthRoot L by rfl]
    dsimp only [C,f]
    field_simp
  · exact Or.inl good

end CircleFiniteWidth.ReLUPreReleaseReduction
