module
public import SmoothDuhamel
public import SmoothNetworkExistence
public import FrozenPopulation
import all MirrorParity
import all SmoothDuhamel
import all SmoothEnergy
import all SmoothNetworkExistence
import all FrozenPopulation
import all SmoothCoercivity
import all CircleInitializationConcentration
import all CircleTangentDrift
import all CircleFlowPath
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-! Differentiation of the physical circle query, including globally frozen initial
hemispheres. A finite measurable partition of the angle can select different smooth
formulas. Its cells are fixed in parameter space, including on their boundaries. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real MirrorParity CircleSmoothDuhamel
open scoped Topology
namespace CircleFiniteWidth.SmoothReadout

private instance finite_angles : IsFiniteMeasure angles := by
  unfold angles
  exact isFiniteMeasure_restrict.mpr (isCompact_Icc.measure_lt_top.ne)

private lemma angle_mem : ∀ᵐ θ ∂angles, θ ∈ Icc 0 (2*π) := ae_restrict_mem measurableSet_Icc

section Partition
variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V]

private lemma select_integrable (sel : ℝ → ι) (hs : ∀ i, MeasurableSet {a | sel a = i})
    (F : ι → ℝ → V) (h : ∀ i, Continuous (F i)) :
    Integrable (fun a => F (sel a) a) angles := by
  classical
  have eq : (fun a => F (sel a) a) = fun a => ∑ i, ({θ | sel θ=i} : Set ℝ).indicator (F i) a := by
    funext a
    simp [Set.indicator_apply]
  rw [eq]
  exact integrable_finsetSum _ fun i _ => ((h i).integrableOn_Icc (μ:=volume)).indicator (hs i)

private def partialD (F : ℝ × E → ℝ) (a : ℝ) (z : E) : E →L[ℝ] ℝ :=
  (fderiv ℝ F (a,z)).comp (ContinuousLinearMap.inr ℝ ℝ E)

omit [FiniteDimensional ℝ E] in
private lemma partialD_has (F : ℝ × E → ℝ) (hf : ContDiff ℝ 1 F) (a : ℝ) (z : E) :
    HasFDerivAt (fun x => F (a,x)) (partialD F a z) z :=
  ((hf.differentiable_one _).hasFDerivAt).comp z ((hasFDerivAt_const a z).prodMk (hasFDerivAt_id z))

omit [FiniteDimensional ℝ E] in
private lemma partialD_cont (F : ℝ × E → ℝ) (hf : ContDiff ℝ 1 F) :
    Continuous (fun az : ℝ × E => partialD F az.1 az.2) := by
  unfold partialD
  exact (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const

/-- A moving parameter can be differentiated under angular integration using only
its derivative at the time in question. Smoothness is in the parameters on each
fixed angle cell. The cell boundaries may include atoms or gate ties. -/
theorem partition_integral_deriv (sel : ℝ → ι) (hs : ∀ i, MeasurableSet {a | sel a=i})
    (F : ι → ℝ × E → ℝ) (hf : ∀ i, ContDiff ℝ 1 (F i))
    {z : ℝ → E} {t : ℝ} {v : E} (hz : HasDerivAt z v t)
    {g : ℝ → ℝ} (hg : ∀ a, HasDerivAt (fun s => F (sel a) (a,z s)) (g a) t) :
    HasDerivAt (fun s => ∫ a, F (sel a) (a,z s) ∂angles) (∫ a, g a ∂angles) t := by
  classical
  let D := fun (x : E) (a : ℝ) => partialD (F (sel a)) a x
  have int (x : E) : Integrable (D x) angles :=
    select_integrable sel hs _ (fun i => (partialD_cont _ (hf i)).comp (continuous_id.prodMk continuous_const))
  have valint (x : E) : Integrable (fun a => F (sel a) (a,x)) angles :=
    select_integrable sel hs _ (fun i => (hf i).continuous.comp (continuous_id.prodMk continuous_const))
  have bnd (i : ι) := (isCompact_Icc (a:=(0:ℝ)) (b:=2*π)).prod (isCompact_closedBall (z t) 1)
    |>.exists_bound_of_continuousOn (partialD_cont _ (hf i)).continuousOn
  choose B hB using bnd
  have deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun x a => F (sel a) (a,x)) (F':=D) (bound:=fun _ => ∑ i, |B i|)
    (Metric.closedBall_mem_nhds (z t) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun x => (valint x).aestronglyMeasurable) (valint _) (int _).aestronglyMeasurable
    (angle_mem.mono fun a ha x hx => (hB (sel a) (a,x) ⟨ha,hx⟩).trans
      ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (B i)) (Finset.mem_univ (sel a)))))
    (integrable_const _) (ae_of_all _ fun a x _ => partialD_has _ (hf _) a x)
  apply (deriv.comp_hasDerivAt t hz).congr_deriv
  rw [ContinuousLinearMap.integral_apply (int _) v]
  exact integral_congr_ae (ae_of_all _ fun a => ((partialD_has _ (hf _) a _).comp_hasDerivAt t hz).unique (hg a))
end Partition


section Query
open CircleTangentDrift
variable {ι : Type*} [Fintype ι] {N L : ℕ}

private def chartOutput (ε : ℝ) (σ : Fin L → ℝ → ℝ)
    (z : ℝ × ((Fin L → Param) × (Fin L → Param))) :=
  ε*∑ j, ((z.2.1 j).1*σ j (MirrorParity.dot (z.2.1 j).2 (anglePoint z.1)) +
          (z.2.2 j).1*σ j (MirrorParity.dot (z.2.2 j).2 (anglePoint z.1)))

private lemma chart_smooth (ε : ℝ) (σ : Fin L → ℝ → ℝ) (hσ : ∀ j, ContDiff ℝ 3 (σ j)) :
    ContDiff ℝ 1 (chartOutput ε σ) := by
  have h (j : Fin L) := (hσ j).of_le (show (1 : WithTop ℕ∞) ≤ 3 by decide)
  unfold chartOutput MirrorParity.dot anglePoint
  fun_prop (disch := apply h)

private lemma chart_kernel_cont (τ : ℝ) {σ : ℝ → ℝ} (hs : ContDiff ℝ 3 σ) (u : Site) (p : Param) :
    Continuous (fun a => kernel τ (smoothSite σ hs (anglePoint a)) u p) := by
  have h := hs.continuous
  have hd := (hs.of_le (show (1 : WithTop ℕ∞)≤3 by decide)).continuous_deriv_one
  unfold kernel val MirrorParity.slope smoothSite MirrorParity.dot anglePoint
  dsimp only
  fun_prop

theorem smooth_kernel_integrable (τ : ℝ) (σ : ℝ → ℝ) (hs : ContDiff ℝ 3 σ) (u : Site) (p : Param) :
    Integrable (fun a => kernel τ (smoothSite σ hs (anglePoint a)) u p) angles :=
  (chart_kernel_cont τ hs u p).integrableOn_Icc

theorem frozen_kernel_integrable (τ : ℝ) (w₀ : Plane) (u : Site) (p : Param) :
    Integrable (fun a => kernel τ (globalFrozen w₀ (anglePoint a)) u p) angles := by
  let F := fun a => kernel τ (frozenSite 1 (anglePoint a)) u p
  have h : Integrable F angles := smooth_kernel_integrable τ (fun z => 1*z) (by fun_prop) u p
  let A := {a | 0 < MirrorParity.dot w₀ (anglePoint a)}
  have ha : MeasurableSet A := (isOpen_lt continuous_const (by unfold MirrorParity.dot anglePoint; fun_prop)).measurableSet
  apply (h.indicator ha).congr
  apply ae_of_all
  intro a
  by_cases h : 0 < MirrorParity.dot w₀ (anglePoint a)
  · simp [A,h,F,globalFrozen]
  · simp [A,h,globalFrozen,kernel,val,frozenSite,MirrorParity.slope]

/-- The angular readout ODE for a finite measurable partition with a fixed activation
per neuron on each cell. No angular integrability, domination, or path uniformity
is assumed. -/
theorem chart_angular_ode (τ ε : ℝ) (sel : ℝ → ι) (hs : ∀ i, MeasurableSet {a | sel a=i})
    (σ : ι → Fin L → ℝ → ℝ) (hσ : ∀ i j, ContDiff ℝ 3 (σ i j))
    (x : Fin L → Fin N → Site) (r : Fin N → ℝ) (P M : Fin L → ℝ → Param) {t : ℝ}
    (hp : ∀ j, HasDerivAt (P j) (ε • field τ r (x j) (P j t)) t)
    (hm : ∀ j, HasDerivAt (M j) (ε • field τ r (x j) (M j t)) t) :
    let u := fun a j => smoothSite (σ (sel a) j) (hσ _ _) (anglePoint a)
    HasDerivAt (angularOutput ε u P M)
      (-rowOp (fun i => circleRow (ε^2) τ u (fun j => x j i) P M t) (rmsCoordinates r)) t := by
  intro u
  let K := fun a i => MirrorParity.empirical (ε^2) τ (u a) (fun j => x j i) P M t
  have ik (i : Fin N) : Integrable (fun a => K a i*r i) angles := by
    apply Integrable.mul_const
    apply select_integrable sel hs (fun k a => (ε^2)*∑ j,
      (kernel τ (smoothSite (σ k j) (hσ _ _) (anglePoint a)) (x j i) (P j t)+
      kernel τ (smoothSite (σ k j) (hσ _ _) (anglePoint a)) (x j i) (M j t)))
    intro k
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (chart_kernel_cont τ (hσ k j) (x j i) _).add (chart_kernel_cont τ (hσ k j) (x j i) _))
  have hz := (hasDerivAt_pi.mpr hp).prodMk (hasDerivAt_pi.mpr hm)
  have h := partition_integral_deriv sel hs (fun k => chartOutput ε (σ k))
    (fun k => chart_smooth ε (σ k) (hσ k)) hz
    (g:=fun a => -rowOp (K a) (rmsCoordinates r))
    (fun a => output_ode τ ε (u a) x r P M hp hm)
  apply (h.const_mul (1/(2*π))).congr_deriv
  simp only [rowOp_rms,integral_neg,integral_div,integral_finsetSum _ (fun i _ => ik i),
    circleRow,integral_mul_const,mul_assoc,←Finset.mul_sum,K]
  ring

theorem smooth_angular_ode (τ ε : ℝ) (σ : ℝ → ℝ) (hs : ContDiff ℝ 3 σ)
    (x : Fin L → Fin N → Site) (r : Fin N → ℝ) (P M : Fin L → ℝ → Param) {t : ℝ}
    (hp : ∀ j, HasDerivAt (P j) (ε • field τ r (x j) (P j t)) t)
    (hm : ∀ j, HasDerivAt (M j) (ε • field τ r (x j) (M j t)) t) :
    let u := fun a (_ : Fin L) => smoothSite σ hs (anglePoint a)
    HasDerivAt (angularOutput ε u P M)
      (-rowOp (fun i => circleRow (ε^2) τ u (fun j => x j i) P M t) (rmsCoordinates r)) t :=
  chart_angular_ode τ ε (fun _ => ()) (by simp) (fun _ _ => σ) (fun _ _ => hs) x r P M hp hm

theorem frozen_angular_ode (τ ε : ℝ) (w₀ : Fin L → Plane)
    (x : Fin L → Fin N → Site) (r : Fin N → ℝ) (P M : Fin L → ℝ → Param) {t : ℝ}
    (hp : ∀ j, HasDerivAt (P j) (ε • field τ r (x j) (P j t)) t)
    (hm : ∀ j, HasDerivAt (M j) (ε • field τ r (x j) (M j t)) t) :
    let u := fun a j => globalFrozen (w₀ j) (anglePoint a)
    HasDerivAt (angularOutput ε u P M)
      (-rowOp (fun i => circleRow (ε^2) τ u (fun j => x j i) P M t) (rmsCoordinates r)) t := by
  let sel := fun a (j : Fin L) => decide (0 < MirrorParity.dot (w₀ j) (anglePoint a))
  have ms (i : Fin L → Bool) : MeasurableSet {a | sel a=i} := by
    have hs : Measurable sel := by
      apply Measurable.of_eval
      intro j
      apply measurable_to_bool
      simp only [sel, preimage, mem_singleton_iff, decide_eq_true_eq]
      exact (isOpen_lt continuous_const (by unfold MirrorParity.dot anglePoint; fun_prop)).measurableSet
    exact (measurableSet_singleton i).preimage hs
  let σ := fun (i : Fin L → Bool) j (z : ℝ) => (if i j then 1 else 0)*z
  have hσ (i : Fin L → Bool) (j : Fin L) : ContDiff ℝ 3 (σ i j) := by dsimp [σ]; fun_prop
  simpa only [σ,sel,decide_eq_true_eq,globalFrozen,smoothSite,frozenSite] using
    chart_angular_ode τ ε sel ms σ hσ x r P M hp hm
end Query


section Gaussian
open CircleFlowPath CircleInitializationConcentration CircleEscapeBridge SmoothCoercivity SmoothEnergy

/-- The very same independent draws, represented as single-neuron triples on each
side of the measurable equivalence. -/
def sampleEquiv (L : ℕ) : Seed L ≃ᵐ (Fin L → Param) :=
  (MeasurableEquiv.curry (Fin L) (Fin 3) ℝ).trans (MeasurableEquiv.piCongrRight fun _ => FrozenPopulation.split)

@[simp] theorem sampleEquiv_apply {L : ℕ} (ω : Seed L) (j : Fin L) :
    sampleEquiv L ω j=(ω (j,0),ω (j,1),ω (j,2)) := rfl

theorem sampleEquiv_law (L : ℕ) : MeasurePreserving (sampleEquiv L) (seedLaw L) (samples gaussianParam L) :=
  (measurePreserving_pi (fun _ : Fin L => atomLaw) (fun _ => gaussianParam) (fun _ => FrozenPopulation.split_law)).comp
    (CircleInitializationConcentration.curry_preserving L)

theorem circleReadout_measurable {m : ℕ} {σ : ℝ → ℝ} (hs : Continuous σ) :
    Measurable (circleReadout (m:=m) σ) := by
  unfold circleReadout
  simp only [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  apply Measurable.div_const
  have h : Continuous (fun q : State m × ℝ => prediction σ q.1 (cos q.2,sin q.2)) := by
    unfold prediction pre
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 (2*π)))).measurable

/-- Population centered two-rate error with its original sign and normalization. -/
def signedError {Ω : Type*} (N : ℕ) (Ys Yf : Ω → ℝ) (c : ℝ) (ω : Ω) : ℝ :=
  (N:ℝ)^2*(Ys ω-Yf ω)-c

private theorem lpNorm_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
    (h : MemLp F 2 μ) : lpNorm F 2 μ = sqrt (∫ ω, F ω^2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h.aestronglyMeasurable]
  simp [Real.sqrt_eq_rpow,Real.norm_eq_abs]

theorem signedError_rms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ys Yf : Ω → ℝ} (hs : MemLp Ys 2 μ) (hf : MemLp Yf 2 μ) (N : ℕ) (c : ℝ) :
    MemLp (signedError N Ys Yf c) 2 μ ∧
    sqrt (∫ ω, (signedError N Ys Yf c ω)^2 ∂μ) ≤
      (N:ℝ)^2*(sqrt (∫ ω, Ys ω^2 ∂μ)+sqrt (∫ ω, Yf ω^2 ∂μ))+|c| := by
  let d : Ω → ℝ := (N:ℝ)^2 • (Ys-Yf)
  have hd : MemLp d 2 μ := (hs.sub hf).const_smul _
  have h : MemLp (signedError N Ys Yf c) 2 μ := hd.sub (memLp_const c)
  refine ⟨h,?_⟩
  rw [←lpNorm_two h,←lpNorm_two hs,←lpNorm_two hf]
  have a := lpNorm_sub_le (g:=fun _ => c) hd (by norm_num)
  have b := lpNorm_sub_le (g:=Yf) hs (by norm_num)
  change lpNorm (d-(fun _ => c)) 2 μ ≤ _
  apply a.trans
  simp [d,lpNorm_const_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left b (sq_nonneg _)

/-- A coordinatewise physical smooth gradient flow on the coercivity sample space has
the same width-independent all-seed second moment as in the flat Gaussian coordinates. -/
theorem sample_physical_rms {L N : ℕ} (hL : 0<L) {τ T : ℝ} (hτ : 0<τ) (ht : 0≤T)
    (σ : ℝ → ℝ) (hc : ContDiff ℝ 1 σ) {K : ℝ} (hK : ∀ t, |deriv σ t|≤K)
    (x : Fin N → ℝ×ℝ) (y : Fin N → ℝ)
    (z : (Fin L → Param) → ℝ → State (L+L))
    (hinit : ∀ ω, z ω 0=mirror ((sampleEquiv L).symm ω))
    (hm : Measurable (fun ω => z ω T))
    (hac : ∀ ω k, AbsolutelyContinuousOnInterval (fun t => z ω t k) 0 T)
    (ode : ∀ ω, ∀ᵐ t, t ∈ uIcc 0 T → ∀ k, HasDerivAt (fun u => z ω u k)
      (velocity τ (fun i => siteJac (1/sqrt (L+L:ℝ)) (fun _ => σ) (x i) (z ω t))
        (gridResidual (1/sqrt (L+L:ℝ)) (fun _ _ => σ) x y (z ω t)) k) t) :
    MemLp (fun ω => circleReadout σ (z ω T)) 2 (samples gaussianParam L) ∧
    sqrt (∫ ω, (circleReadout σ (z ω T))^2 ∂samples gaussianParam L) ≤
      3*(((1+max 1 τ*loss y)*(|σ 0|+3*K))*(1+T)) := by
  let e := sampleEquiv L
  have mp := sampleEquiv_law L
  have h := physical_gaussian_circle_rms hL hτ ht σ hc hK x y (fun s => z (e s))
    (fun s => (hinit (e s)).trans (congrArg mirror (e.symm_apply_apply s)))
    (((circleReadout_measurable hc.continuous).comp (hm.comp e.measurable)).aestronglyMeasurable)
    (fun s => hac (e s)) (fun s => ode (e s))
  have v := h.1.comp_measurePreserving mp.symm
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_def, e,MeasurableEquiv.apply_symm_apply] using v
  · simpa only [e,mp.integral_comp' (fun ω => circleReadout σ (z ω T)^2)] using h.2



def physicalRate (fast : Bool) : ℝ := if fast then 2 else 1/2

/-- Uniform finite-time bound for the *signed paired* physical contrast, centered at
any deterministic predictor with the indicated bound. The two flows use the identical
Gaussian draw. Taking the predictor bound uniform in time yields a single constant
on the exceptional event, without an inverse empirical Gram. -/
theorem physical_signed_rms {L N : ℕ} (hL : 0<L) {T : ℝ} (ht : 0≤T)
    (σ : ℝ → ℝ) (hc : ContDiff ℝ 1 σ) {K : ℝ} (hK : ∀ t, |deriv σ t|≤K)
    (x : Fin N → ℝ×ℝ) (y : Fin N → ℝ)
    (z : Bool → (Fin L → Param) → ℝ → State (L+L))
    (hinit : ∀ b ω, z b ω 0=mirror ((sampleEquiv L).symm ω))
    (hm : ∀ b, Measurable (fun ω => z b ω T))
    (hac : ∀ b ω k, AbsolutelyContinuousOnInterval (fun t => z b ω t k) 0 T)
    (ode : ∀ b ω, ∀ᵐ t, t ∈ uIcc 0 T → ∀ k, HasDerivAt (fun u => z b ω u k)
      (velocity (physicalRate b) (fun i => siteJac (1/sqrt (L+L:ℝ)) (fun _ => σ) (x i) (z b ω t))
        (gridResidual (1/sqrt (L+L:ℝ)) (fun _ _ => σ) x y (z b ω t)) k) t)
    {c C : ℝ} (hC : |c|≤C) :
    let Y := fun b ω => circleReadout σ (z b ω T)
    let D := signedError N (Y false) (Y true) c
    MemLp D 2 (samples gaussianParam L) ∧
    sqrt (∫ ω, (D ω)^2 ∂samples gaussianParam L) ≤
      (6*(N:ℝ)^2*(1+2*loss y)*(|σ 0|+3*K)+C)*(1+T) := by
  intro Y D
  have pos (b : Bool) : 0 < physicalRate b := by cases b <;> norm_num [physicalRate]
  have bnd (b : Bool) := sample_physical_rms hL (pos b) ht σ hc hK x y (z b)
    (hinit b) (hm b) (hac b) (ode b)
  have e := signedError_rms (bnd false).1 (bnd true).1 N c
  refine ⟨e.1,e.2.trans ?_⟩
  have h1 := (bnd false).2
  have h2 := (bnd true).2
  norm_num [physicalRate] at h1 h2
  have pK := (abs_nonneg _).trans (hK 0)
  have ly : 0 ≤ loss y := by unfold loss; positivity
  have lt : 0 ≤ 1+T := by linarith
  have cT := mul_nonneg ((abs_nonneg _).trans hC) ht
  have h1' : 3*((1+loss y)*(|σ 0|+3*K)*(1+T))≤3*((1+2*loss y)*(|σ 0|+3*K)*(1+T)) := by
    gcongr; linarith
  have m := mul_le_mul_of_nonneg_left (add_le_add (h1.trans h1') h2) (sq_nonneg (N:ℝ))
  linarith only [m,hC,cT]

/-- Parameter triple of one physical neuron, independent of its branch label. -/
def neuron {m : ℕ} (z : State m) (j : Fin m) : Param := (z (j,0),z (j,1),z (j,2))

theorem smooth_angular_physical {L : ℕ} (σ : ℝ → ℝ) (hs : ContDiff ℝ 3 σ)
    (z : ℝ → State (L+L)) (t : ℝ) :
    angularOutput (1/sqrt (L+L:ℝ)) (fun a _ => smoothSite σ hs (anglePoint a))
      (fun j s => neuron (z s) (Fin.castAdd L j)) (fun j s => neuron (z s) (Fin.natAdd L j)) t =
      circleReadout σ (z t) := by
  unfold angularOutput circleReadout angles
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by positivity)]
  rw [one_div,inv_mul_eq_div]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    simp [CircleSmoothDuhamel.output,prediction,Fin.sum_univ_add,Finset.sum_add_distrib,neuron,val,smoothSite,
      anglePoint,MirrorParity.dot,CircleFlowPath.pre,one_div,inv_mul_eq_div]



/-- The physical frozen output uses the same gate on both members of each
original pair, at every circle query and all subsequent states. -/
theorem frozen_angular_physical {L : ℕ} (ω : Seed L) (z : ℝ → State (L+L)) (t : ℝ) :
    angularOutput (1/sqrt (L+L:ℝ))
      (fun a j => globalFrozen (ω (j,1),ω (j,2)) (anglePoint a))
      (fun j s => neuron (z s) (Fin.castAdd L j)) (fun j s => neuron (z s) (Fin.natAdd L j)) t =
      frozenReadout (mirror ω) (z t) := by
  unfold angularOutput frozenReadout angles
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by positivity)]
  rw [one_div,inv_mul_eq_div]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun a => by
    simp only [CircleSmoothDuhamel.output,Fin.sum_univ_add,Finset.sum_add_distrib,neuron,val,globalFrozen,
      frozenSite,anglePoint,MirrorParity.dot,pre,one_div,inv_mul_eq_div,Nat.cast_add,mirror,
      Fin.addCases_left,Fin.addCases_right,Fin.isValue]
    congr 1
    apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro j _
    all_goals (by_cases h : 0 < cos a*ω (j,1)+sin a*ω (j,2) <;> simp [h])

def gate (s : ℝ) := if 0<s then (1:ℝ) else 0
private theorem gate_abs (s : ℝ) : |gate s|≤1 := by unfold gate; split <;> norm_num

def frozenFeature {m : ℕ} (z₀ : State m) (x : Plane) (j : Fin m) (s : ℝ) :=
  gate (pre z₀ j x)*s

private theorem mirror_frozen_zero {L : ℕ} (ω : Seed L) (x : Plane) :
    (∑ j, (mirror ω) (j,0)*frozenFeature (mirror ω) x j (pre (mirror ω) j x))=0 := by
  rw [Fin.sum_univ_add]
  simp only [frozenFeature,pre,mirror,Fin.addCases_left,Fin.addCases_right]
  simp

open CircleTangentDrift in
private theorem frozen_mirror_growth {L : ℕ} (ω : Seed L) (z : State (L+L)) :
    |frozenReadout (mirror ω) z| ≤ radius (z-mirror ω)*
      ((2*radius (mirror ω)+radius (z-mirror ω))/sqrt (L+L:ℝ)) := by
  let z₀ := mirror ω
  let d := z-z₀
  let num := fun (x : Plane) (j : Fin (L+L)) => z (j,0)*frozenFeature z₀ x j (pre z j x)
  have point (x : Plane) (hx : UnitInput x) : |∑ j, num x j| ≤ 2*radius z₀*radius d+(radius d)^2 := by
    rw [←sub_zero (∑ j, num x j),←mirror_frozen_zero ω x,←Finset.sum_sub_distrib]
    have k (j : Fin (L+L)) :
        |num x j-z₀ (j,0)*frozenFeature z₀ x j (pre z₀ j x)|≤2*(length z₀ j*length d j)+(length d j)^2 := by
      have cur : |z (j,0)|≤ length z₀ j+length d j := by
        simpa [d] using (abs_add_le (z₀ (j,0)) (d (j,0))).trans
          (add_le_add (readout_bound z₀ j) (readout_bound d j))
      have eq : num x j-z₀ (j,0)*frozenFeature z₀ x j (pre z₀ j x) =
          gate (pre z₀ j x)*(d (j,0)*pre z₀ j x+z (j,0)*pre d j x) := by
        simp [num,frozenFeature,d,pre];ring
      rw [eq,abs_mul]
      apply (mul_le_mul_of_nonneg_right (gate_abs _) (abs_nonneg _)).trans
      rw [one_mul]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul]
      have a := mul_le_mul (readout_bound d j) (pre_bound z₀ j x hx) (abs_nonneg _) (sqrt_nonneg _)
      have b := mul_le_mul cur (pre_bound d j x hx) (abs_nonneg _)
        (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      nlinarith only [a,b]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have k' := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => k j)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum] at k'
    have dot : (∑ j, length z₀ j*length d j) ≤ radius z₀*radius d := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    rw [radius_sq]
    exact k'.trans (by unfold size; linarith only [dot])
  have normpt (a : ℝ) : ‖(∑ j, num (anglePoint a) j)/sqrt (L+L:ℝ)‖ ≤
      (2*radius z₀*radius d+(radius d)^2)/sqrt (L+L:ℝ) := by
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (point _ (by simp [anglePoint,UnitInput])) (sqrt_nonneg _)
  have it := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π) (fun a _ => normpt a)
  rw [sub_zero,abs_of_pos (by positivity : (0:ℝ)<2*π),Real.norm_eq_abs] at it
  have eq : frozenReadout z₀ z = (∫ a in (0:ℝ)..2*π, (∑ j, num (anglePoint a) j)/sqrt (L+L:ℝ))/(2*π) := by
    unfold frozenReadout
    congr 1
    apply intervalIntegral.integral_congr
    intro a _
    simp only [Nat.cast_add,num,frozenFeature,gate,anglePoint,ite_mul,one_mul,zero_mul]
  rw [eq,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*π),div_le_iff₀ (by positivity)]
  exact it.trans_eq (by dsimp only [d,z₀];ring)

theorem frozenFeature_eq_linearSite {m N : ℕ} (z₀ : State m) (x : Fin N → Plane) :
    (fun i => frozenFeature z₀ (x i)) =
      SmoothNetworkExistence.linearSite (SmoothNetworkExistence.mask x z₀) := by
  funext i j u
  simp [frozenFeature,gate,SmoothNetworkExistence.linearSite,SmoothNetworkExistence.mask,ite_mul]

set_option maxHeartbeats 700000 in
/-- The all-input frozen bilinear network has the same linear-in-horizon RMS
envelope. Its current hidden coordinates evolve; only the initial gate is frozen. -/
theorem frozen_sample_physical_rms {L N : ℕ} (hL : 0<L) {τ T : ℝ} (hτ : 0<τ) (ht : 0≤T)
    (x : Fin N → Plane) (y : Fin N → ℝ)
    (z : (Fin L → Param) → ℝ → State (L+L))
    (hinit : ∀ ω, z ω 0=mirror ((sampleEquiv L).symm ω))
    (hm : Measurable (fun ω => z ω T))
    (hac : ∀ ω k, AbsolutelyContinuousOnInterval (fun t => z ω t k) 0 T)
    (ode : ∀ ω, let σ := fun i => frozenFeature (z ω 0) (x i)
      ∀ᵐ t, t ∈ uIcc 0 T → ∀ k, HasDerivAt (fun u => z ω u k)
      (velocity τ (fun i => siteJac (1/sqrt (L+L:ℝ)) (σ i) (x i) (z ω t))
        (gridResidual (1/sqrt (L+L:ℝ)) σ x y (z ω t)) k) t) :
    let F := fun ω => frozenReadout (z ω 0) (z ω T)
    MemLp F 2 (samples gaussianParam L) ∧
    sqrt (∫ ω, F ω^2 ∂samples gaussianParam L) ≤ 9*(1+max 1 τ*loss y)*(1+T) := by
  intro F
  let e := sampleEquiv L
  let E := max 1 τ*loss y
  have hE : 0≤E := mul_nonneg (le_max_of_le_left zero_le_one) (by unfold loss; positivity)
  have hw : 0<L+L := by omega
  have mF : Measurable F := by
    have mi : Measurable (fun ω => z ω 0) := by
      simp only [hinit]; exact (SmoothNetworkExistence.mirror_continuous L).measurable.comp e.symm.measurable
    exact (SmoothNetworkExistence.measurable_frozenReadout (m:=L+L)).comp (mi.prodMk hm)
  have h := mirror_rms hL (F:=F ∘ e) (mF.comp e.measurable).aestronglyMeasurable
    (B:=((1+E)*3)*(1+T)) (by positivity) (by
      apply ae_of_all
      intro s
      let σ := fun i => frozenFeature (z (e s) 0) (x i)
      have ih : z (e s) 0=mirror s := (hinit _).trans (congrArg _ (e.symm_apply_apply s))
      have en := physical_energy hτ ht (1/sqrt (L+L:ℝ)) σ (K:=1)
        (fun i j => by change ContDiff ℝ 1 (fun u : ℝ => gate (pre (z (e s) 0) j (x i))*u); fun_prop)
        (fun i j => by
          change LipschitzWith 1 (fun u : ℝ => gate (pre (z (e s) 0) j (x i))*u)
          by_cases h : 0<pre (z (e s) 0) j (x i)
          · simpa [gate,h] using! (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ))
          · simpa [gate,h] using (LipschitzWith.const' (α:=ℝ) (K:=1) (0:ℝ)))
        x y (z (e s)) (hac _) (ode _)
      have rr (i : Fin N) : gridResidual (1/sqrt (L+L:ℝ)) σ x y (z (e s) 0) i= -y i := by
        simp [gridResidual,siteOutput,σ,ih,mirror_frozen_zero]
      have energy : (∑ k, ∫ t in 0..T, deriv (fun u => z (e s) u k) t^2) ≤ E := by
        simpa only [E,loss,rr,neg_sq] using en.2
      have disp := displacement_from_energy _ ht (hac (e s)) en.1 energy
      rw [ih] at disp
      have growth := frozen_mirror_growth s (z (e s) T)
      change |frozenReadout (z (e s) 0) (z (e s) T)|≤_
      rw [ih]
      apply growth.trans
      have C := growth_factor hw (a:=0) (K:=1) ht hE zero_le_one le_rfl (sqrt_nonneg (size (mirror s)))
      simp only [zero_add,mul_one,one_mul,Nat.cast_add] at C
      apply le_trans (b:=sqrt (T*E)*((2*radius (mirror s)+sqrt (T*E))/sqrt (L+L:ℝ)))
      · apply mul_le_mul disp
        · exact div_le_div_of_nonneg_right (add_le_add_right disp _) (sqrt_nonneg _)
        · exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (sqrt_nonneg _)) (sqrt_nonneg _)
        · exact sqrt_nonneg _
      · apply C.trans_eq
        unfold normalizedSize
        rw [Real.sqrt_div (show 0≤size (mirror s) from Finset.sum_nonneg fun _ _ => sq_nonneg _)])
  have mp := sampleEquiv_law L
  have v := h.1.comp_measurePreserving mp.symm
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_def,e,MeasurableEquiv.apply_symm_apply] using v
  · have b := h.2
    simp only [Function.comp_apply,e,mp.integral_comp' (fun w => F w^2)] at b
    exact b.trans_eq (by dsimp [E]; ring)

end Gaussian

end CircleFiniteWidth.SmoothReadout
