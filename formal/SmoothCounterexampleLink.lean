import CounterexampleFlow
import CounterUniformGap
import SmoothBias
import SmoothPopulationSlope
import SmoothPathsExistence
import Mathlib.Tactic

/-! The smooth counterexample in the same Cartesian Gaussian law, two-branch
network and signed observable used for the positive finite-time theorem. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory MirrorParity
open scoped Topology ENNReal
namespace CircleFiniteWidth.SmoothCounterexampleLink
open ActivationBands CounterGeometry CounterModel CounterExpectation CounterTraining
open SmoothStaticAtom SmoothGoodDynamics SmoothCoercivity

def model : Model := .smooth sigma sigma_smooth

def index (b : ℕ) : Pair b ≃ Fin (3*b) := finProdFinEquiv
def coordIndex (b : ℕ) := (index b).prodCongr (Equiv.refl (Fin 3))
def angle (i : Fin 3) := (2*π/3)*(i.val:ℝ)

def flat (b : ℕ) := MeasurableEquiv.piCongrLeft (fun _ : Fin (3*b) × Fin 3 => ℝ) (coordIndex b)

/-- A Gaussian coordinate relabelling followed by an independent orthogonal
rotation of the hidden plane at each of the three training nodes. -/
def sampleEquiv (b : ℕ) : Seed b ≃ᵐ (Fin (3*b) → Param) :=
  ((flat b).trans (SmoothReadout.sampleEquiv (3*b))).trans
    (MeasurableEquiv.piCongrRight fun j => SmoothPopulationSlope.rotateSeed (angle (((index b).symm j).1)))

theorem sample_law (b : ℕ) : MeasurePreserving (sampleEquiv b)
    (gaussianLaw (Pair b)) (samples gaussianParam (3*b)) := by
  have hf : MeasurePreserving (flat b) (gaussianLaw (Pair b)) (CircleEscapeBridge.seedLaw (3*b)) :=
    measurePreserving_piCongrLeft (fun _ : Fin (3*b) × Fin 3 => gaussianReal 0 1) (coordIndex b)
  exact (measurePreserving_pi (fun _ : Fin (3*b) => gaussianParam) (fun _ => gaussianParam)
    (fun j => SmoothPopulationSlope.rotateSeed_law (angle (((index b).symm j).1)))).comp
    ((SmoothReadout.sampleEquiv_law (3*b)).comp hf)

private theorem flat_apply {b : ℕ} (s : Seed b) (p : Pair b) (k : Fin 3) :
    flat b s (index b p,k) = s (p,k) := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin (3*b) × Fin 3 => ℝ) (coordIndex b)) s ((coordIndex b) (p,k)) = _
  simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]

variable (hg : ∀ i : Fin 3, circleGrid 3 i = node i)

include hg in
theorem sample_apply {b : ℕ} (s : Seed b) (p : Pair b) :
    sampleEquiv b s (index b p) = (s (p,0),frame p.1 (s (p,1)) (s (p,2))) := by
  have e : (cos (angle p.1),sin (angle p.1)) = node p.1 := hg p.1
  change SmoothPopulationSlope.rotateSeed _ (SmoothReadout.sampleEquiv _ (flat b s) (index b p)) = _
  rw [Equiv.symm_apply_apply,SmoothReadout.sampleEquiv_apply]
  simp only [flat_apply]
  change (s (p,0),SmoothPopulationSlope.rotate (angle p.1) (s (p,1),s (p,2))) = _
  rw [SmoothPopulationSlope.rotate_coords]
  simp [frame,←e,mul_comm]

def particle {b : ℕ} (P Q : Fin (3*b) → ℝ → Param) (n : Neuron b) (t : ℝ) :=
  if n.2 then Q (index b n.1) t else P (index b n.1) t

def amps {b : ℕ} (P Q : Fin (3*b) → ℝ → Param) (t : ℝ) (n : Neuron b) := (particle P Q n t).1
def hidden {b : ℕ} (P Q : Fin (3*b) → ℝ → Param) (t : ℝ) (n : Neuron b) := (particle P Q n t).2

theorem particle_sum {b : ℕ} (P Q : Fin (3*b) → ℝ → Param) (t : ℝ) (h : Param → ℝ) :
    ∑ n : Neuron b, h (particle P Q n t) =
      ∑ j, (h (P j t) + h (Q j t)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,particle,ite_true,ite_false,Bool.false_eq_true]
  simpa only [add_comm] using (index b).sum_comp (fun j => h (P j t) + h (Q j t))

theorem width_kick (b : ℕ) : SmoothKernelMotion.kick (3*b) = (rootWidth b)⁻¹ := by
  unfold SmoothKernelMotion.kick rootWidth
  push_cast
  ring_nf

theorem dot_eq (u v : Plane) : MirrorParity.dot u v = CounterGeometry.dot u v := by
  unfold MirrorParity.dot CounterGeometry.dot
  ring

include hg in
theorem raw_eq {b : ℕ} (z : Fin (3*b) → Param) (P Q : Fin (3*b) → ℝ → Param) (t : ℝ) (i : Fin 3) :
    rawR model z target P Q t i = CounterGrid.gridOutput (amps P Q t) (hidden P Q t) i - target i := by
  unfold rawR MirrorParity.residual CounterGrid.gridOutput
  rw [width_kick]
  simp only [model,training,Model.site,smoothSite,val,hg,dot_eq]
  rw [div_eq_inv_mul]
  congr 2
  exact (particle_sum P Q t (fun p => p.1*sigma (CounterGeometry.dot p.2 (node i)))).symm

theorem readout_eq {b : ℕ} (z : Fin (3*b) → Param) (P Q : Fin (3*b) → ℝ → Param) (t : ℝ) :
    SmoothGoodDynamics.readout model z P Q t =
      population sigma (rootWidth b)⁻¹ (amps P Q t) (hidden P Q t) := by
  unfold SmoothGoodDynamics.readout CircleSmoothDuhamel.angularOutput CounterGeometry.population
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]
  rw [one_div,inv_mul_eq_div]
  congr 1
  unfold angles
  rw [integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  apply ae_of_all
  intro a
  unfold CircleSmoothDuhamel.output
  simp only [model,query,Model.site,smoothSite,val,anglePoint,MirrorParity.dot,width_kick]
  congr 1
  simpa only [amps,hidden,mul_comm (cos a),mul_comm (sin a)] using
    (particle_sum P Q t (fun p => p.1*sigma (p.2.1*cos a+p.2.2*sin a))).symm

include hg in
theorem paths_solve {b : ℕ} {τ : ℝ} {s : Seed b} {P Q : Fin (3*b) → ℝ → Param}
    (H : Paths model τ (sampleEquiv b s) target P Q) :
    Solves s τ (amps P Q) (hidden P Q) := by
  let z := sampleEquiv b s
  let A := amps P Q
  let W := hidden P Q
  let r := rawR model z target P Q
  have hi (n : Neuron b) : particle P Q n 0 = (baseA s n,frame n.1.1 (s (n.1,1)) (s (n.1,2))) := by
    rcases n with ⟨j,f⟩
    cases f <;> simp only [particle,baseA,signRead,Bool.false_eq_true,ite_false,ite_true,
      H.positive_init,H.negative_init,sample_apply hg,reflect_apply]
  have hres (t : ℝ) (i : Fin 3) : residualScale (A t) (W t) i = -r t i/(3*rootWidth b) := by
    unfold residualScale
    rw [show r t i = _ from raw_eq hg z P Q t i]
    dsimp only [A,W]
    ring
  have d (t : ℝ) (ht : 0≤t) (n : Neuron b) : HasDerivAt (particle P Q n)
      (SmoothKernelMotion.kick (3*b) • MirrorParity.field τ (r t) (training model z (index b n.1)) (particle P Q n t)) t := by
    rcases n with ⟨j,f⟩
    cases f
    · change HasDerivAt (P _) _ t
      simpa only [particle,Bool.false_eq_true,ite_false,z,r] using H.positive_ode (index b j) t ht
    · change HasDerivAt (Q _) _ t
      simpa only [particle,ite_true,z,r] using H.negative_ode (index b j) t ht
  refine ⟨fun n => congrArg Prod.fst (hi n),fun n => congrArg Prod.snd (hi n),?_,?_⟩
  · intro t ht n
    have h := (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt t (d t ht n)
    apply h.congr_deriv
    change (SmoothKernelMotion.kick (3*b) • MirrorParity.field τ (r t) (training model z (index b n.1)) (particle P Q n t)).1 = _
    simp only [MirrorParity.field,Prod.smul_fst,smul_eq_mul,
      width_kick,training,model,Model.site,smoothSite,val,dot_eq,hg,Nat.cast_ofNat]
    change _ = ∑ i, residualScale (A t) (W t) i * _
    simp_rw [hres]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = _*sigma (CounterGeometry.dot (particle P Q n t).2 (node i))
    ring
  · intro t ht n
    have h := (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt t (d t ht n)
    apply h.congr_deriv
    change (SmoothKernelMotion.kick (3*b) • MirrorParity.field τ (r t) (training model z (index b n.1)) (particle P Q n t)).2 = _
    ext
    all_goals
      simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul,
        MirrorParity.field,width_kick,training,model,Model.site,smoothSite,MirrorParity.slope,
        dot_eq,hg,Nat.cast_ofNat,Prod.fst_sum,Prod.snd_sum]
      change _ = ∑ i, (residualScale (A t) (W t) i * τ * A t n * deriv sigma (CounterGeometry.dot (W t n) (node i))) * _
      simp_rw [hres]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [A,W,amps,hidden]
      ring

/-- Cartesian seeds whose inverse rotated coordinates lie in at least one
of the explicit disjoint interpolation boxes. -/
def rare (b : ℕ) : Set (Fin (3*b) → Param) :=
  (sampleEquiv b).symm ⁻¹' ⋃ k : ℕ, box (Pair b) (bandCenter k)

theorem measurable_rare (b : ℕ) : MeasurableSet (rare b) :=
  (MeasurableSet.iUnion (fun k => measurableSet_box (Pair b) (bandCenter k))).preimage
    (sampleEquiv b).symm.measurable

theorem in_rare {b k : ℕ} {s : Seed b} (hs : s ∈ box (Pair b) (bandCenter k)) :
    sampleEquiv b s ∈ rare b := by
  change (sampleEquiv b).symm (sampleEquiv b s) ∈ ⋃ i : ℕ, box (Pair b) (bandCenter i)
  rw [MeasurableEquiv.symm_apply_apply]
  exact mem_iUnion.mpr ⟨k,hs⟩

theorem box_limit {b k : ℕ} (hb : 8≤b) {P Q : SmoothBias.Branch (3*b)}
    (H : SmoothBias.Physical model target P Q) {s : Seed b} (hs : s ∈ box (Pair b) (bandCenter k))
    (q : Bool) :
    let z := sampleEquiv b s
    Tendsto (SmoothGoodDynamics.readout model z (P q z) (Q q z)) atTop (𝓝 (endY s k (SmoothBias.rate q))) := by
  let z := sampleEquiv b s
  have hp := paths_solve CounterUniformGap.grid_eq_node (H.paths q z)
  have hu : SmoothBias.rate q ≤ 2 := by cases q <;> norm_num [SmoothBias.rate]
  have h := actual_population_limit hb hs (SmoothBias.rate_pos q) hu (Counterexample.height_le_hundredth k) hp
  change Tendsto (fun t => SmoothGoodDynamics.readout model z (P q z) (Q q z) t) atTop _
  simpa only [readout_eq] using h

/-- On each rare box both rates interpolate and have ordinary limits for every
readout weight and hidden vector of the actual nonlinear ODE. -/
theorem box_parameter_limits {b k : ℕ} (hb : 8≤b) {P Q : SmoothBias.Branch (3*b)}
    (H : SmoothBias.Physical model target P Q) {s : Seed b} (hs : s ∈ box (Pair b) (bandCenter k))
    (q : Bool) :
    let z := sampleEquiv b s
    let τ := SmoothBias.rate q
    (∀ n, Tendsto (fun t => amps (P q z) (Q q z) t n) atTop (𝓝 (endRead s k τ n))) ∧
    (∀ n, Tendsto (fun t => hidden (P q z) (Q q z) t n) atTop (𝓝 (weight s k τ (endClock s k τ) n))) ∧
    ∀ i, CounterGrid.gridOutput (endRead s k τ) (weight s k τ (endClock s k τ)) i=target i := by
  let z := sampleEquiv b s
  have hp := paths_solve CounterUniformGap.grid_eq_node (H.paths q z)
  have hu : SmoothBias.rate q ≤ 2 := by cases q <;> norm_num [SmoothBias.rate]
  obtain ⟨A,W,sol,la,lw,interp⟩ := trains_on_box hb hs (SmoothBias.rate_pos q) hu (Counterexample.height_le_hundredth k)
  refine ⟨fun n => (la n).congr' ?_, fun n => (lw n).congr' ?_,interp⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact congrFun (solution_unique sol hp ht).1 n
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact congrFun (solution_unique sol hp ht).2 n

theorem on_boxes_converge {b : ℕ} (hb : 8≤b) {P Q : SmoothBias.Branch (3*b)}
    (H : SmoothBias.Physical model target P Q) {z : Fin (3*b) → Param} (hz : z∈rare b) (q : Bool) :
    ∃ v : ℝ, Tendsto (SmoothGoodDynamics.readout model z (P q z) (Q q z)) atTop (𝓝 v) := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  refine ⟨endY ((sampleEquiv b).symm z) k (SmoothBias.rate q),?_⟩
  simpa only [MeasurableEquiv.apply_symm_apply] using box_limit hb H hk q

/-- The actual two branches converge on the rare set and their limits have
zero residual in the released network's own grid and normalization. -/
theorem on_boxes_interpolate {b : ℕ} (hb : 8≤b) {P Q : SmoothBias.Branch (3*b)}
    (H : SmoothBias.Physical model target P Q) {z : Fin (3*b) → Param} (hz : z∈rare b) (q : Bool) :
    ∃ p v : Fin (3*b) → Param,
      (∀ j, Tendsto (P q z j) atTop (𝓝 (p j))) ∧ (∀ j, Tendsto (Q q z j) atTop (𝓝 (v j))) ∧
      MirrorParity.residual (SmoothKernelMotion.kick (3*b)) (training model z) target p v = 0 := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  let s := (sampleEquiv b).symm z
  let τ := SmoothBias.rate q
  let ep := fun n : Neuron b => (endRead s k τ n,weight s k τ (endClock s k τ) n)
  let u := fun j : Fin (3*b) => ep ((index b).symm j,false)
  let v := fun j : Fin (3*b) => ep ((index b).symm j,true)
  obtain ⟨ha,hw,interp⟩ := box_parameter_limits hb H hk q
  simp only [MeasurableEquiv.apply_symm_apply] at ha hw
  have ll (n : Neuron b) : Tendsto (particle (P q z) (Q q z) n) atTop (𝓝 (ep n)) :=
    (ha n).prodMk_nhds (hw n)
  refine ⟨u,v,fun j => ?_,fun j => ?_,?_⟩
  · have h := ll ((index b).symm j,false)
    change Tendsto (P q z ((index b) ((index b).symm j))) atTop (𝓝 (u j)) at h
    simpa only [Equiv.apply_symm_apply] using h
  · have h := ll ((index b).symm j,true)
    change Tendsto (Q q z ((index b) ((index b).symm j))) atTop (𝓝 (v j)) at h
    simpa only [Equiv.apply_symm_apply] using h
  · let U := fun j (_:ℝ) => u j
    let V := fun j (_:ℝ) => v j
    have h (n : Neuron b) : particle U V n 0 = ep n := by
      rcases n with ⟨j,f⟩
      cases f <;> simp [particle,U,V,u,v]
    funext i
    have he := raw_eq CounterUniformGap.grid_eq_node z U V 0 i
    change _ = (0:ℝ)
    change rawR model z target U V 0 i = 0
    rw [he]
    have aeq : amps U V 0 = endRead s k τ := funext fun n => congrArg Prod.fst (h n)
    have weq : hidden U V 0 = weight s k τ (endClock s k τ) := funext fun n => congrArg Prod.snd (h n)
    rw [aeq,weq,interp,sub_self]

/-- Divergence of the positive part of the signed physical grid-size-squared contrast,
even after restricting the actual Cartesian Gaussian law to the convergent boxes. -/
theorem restricted_contrast_top {b : ℕ} (hb : 8≤b) {P Q : SmoothBias.Branch (3*b)}
    (H : SmoothBias.Physical model target P Q) :
    ∫⁻ z in rare b, ENNReal.ofReal (SmoothBias.contrast 3 model P Q none z)
      ∂samples gaussianParam (3*b) = ⊤ := by
  classical
  let d := fun z => SmoothBias.observed model P Q z false none - SmoothBias.observed model P Q z true none
  let f := (rare b).indicator d
  have inf := Counterexample.endpoint_positive_infinite hb (fun s => f (sampleEquiv b s)) (by
    apply Eventually.of_forall
    intro k s hs
    rw [show f (sampleEquiv b s) = d (sampleEquiv b s) from indicator_of_mem (in_rare hs) _]
    dsimp only [d,SmoothBias.observed]
    rw [(box_limit hb H hs false).limUnder_eq,(box_limit hb H hs true).limUnder_eq]
    rfl)
  have transfer := MeasurePreserving.lintegral_map_equiv (fun z => ENNReal.ofReal (f z)) (sampleEquiv b) (sample_law b)
  rw [←transfer] at inf
  rw [← lintegral_indicator (measurable_rare b)]
  apply top_unique
  rw [←inf]
  apply lintegral_mono
  intro z
  by_cases hz : z∈rare b
  · simp only [f,indicator_of_mem hz]
    change ENNReal.ofReal (d z) ≤ ENNReal.ofReal ((3:ℝ)^2*d z)
    rcases le_or_gt 0 (d z) with h|h
    · exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · simp [ENNReal.ofReal_eq_zero.mpr h.le]
  · simp [f,indicator_of_notMem hz]

theorem contrast_not_integrable {b : ℕ} (hb : 8≤b) {P Q : SmoothBias.Branch (3*b)}
    (H : SmoothBias.Physical model target P Q) :
    ¬ Integrable (SmoothBias.contrast 3 model P Q none) (samples gaussianParam (3*b)) := by
  intro hi
  have hh := (restricted_contrast_top hb H).ge
  have upper := lintegral_mono (μ:=(samples gaussianParam (3*b)).restrict (rare b))
    (fun z => Real.ofReal_le_enorm (SmoothBias.contrast 3 model P Q none z))
  exact (not_lt_of_ge (hh.trans upper)) (hi.integrableOn (s:=rare b)).hasFiniteIntegral

theorem target_mean : (∑ i : Fin 3, target i)/(3:ℝ) = 1 := by
  norm_num [Fin.sum_univ_three,target,node]

theorem derivative_witness : ∃ D : ℝ, 1≤D ∧ |sigma 0|≤D ∧
    (∀ x, |deriv sigma x|≤D) ∧ (∀ x, |deriv (deriv sigma) x|≤D) ∧
    ∀ x, |deriv (deriv (deriv sigma)) x|≤D := by
  obtain ⟨B,hB⟩ := sigma_bounded
  obtain ⟨C,hC⟩ := sigma_derivatives_bounded 1
  obtain ⟨D,hD⟩ := sigma_derivatives_bounded 2
  obtain ⟨E,hE⟩ := sigma_derivatives_bounded 3
  let M := max 1 (max B (max C (max D E)))
  have hd : D ≤ M := (le_max_left D E).trans ((le_max_right C _).trans ((le_max_right B _).trans (le_max_right _ _)))
  have he : E ≤ M := (le_max_right D E).trans ((le_max_right C _).trans ((le_max_right B _).trans (le_max_right _ _)))
  refine ⟨M,le_max_left _ _,(hB 0).trans ((le_max_left B _).trans (le_max_right _ _)),
    fun x => ?_,fun x => ?_, fun x => ?_⟩
  · simpa only [iteratedDeriv_one] using (hC x).trans ((le_max_left C _).trans ((le_max_right B _).trans (le_max_right _ _)) : C≤M)
  · simpa only [show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] using (hD x).trans hd
  · simpa only [show 3=2+1 by rfl,show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] using (hE x).trans he

theorem analytic_hypotheses :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) sigma ∧ (∀ n : ℕ, ∃ C : ℝ, ∀ x, |iteratedDeriv n sigma x| ≤ C) ∧
    ∃ lam : ℝ, 0<lam ∧ SmoothBias.PopulationGap 3 model lam :=
  ⟨sigma_smooth,sigma_derivatives_bounded,CounterUniformGap.gap⟩

end CircleFiniteWidth.SmoothCounterexampleLink
