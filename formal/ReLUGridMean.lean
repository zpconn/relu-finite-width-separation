module
public import ReLUGridExpansion
public import ReLUFaceSamples
public import ReLURowTail
public import ReLUTypicalResidual
import all ReLUTypicalResidual
import all ReLUMarkedConvergence
import all ReLUUniformTracking
import all ReLUTargetModes
import all StrataDynamics
import all ReLUGridExpansion
import all ReLUBulkExpectation
import all ReLUFaceSamples
import all MirrorParity
import all CircleTangentDrift
import all CircleFlowPath
import all ReLUExperiment
import all ReLUTubeProbability
import all ReLUMirroredLocalization
import all ReLULocalization
import all MirroredMoments
import all SmoothStaticTaylor
import Mathlib.Tactic

/-! Seed-averaged physical Gram expansion with every singleton-face gate
retained. The estimate is entrywise and can be tested with signed nonuniform
rows as well as the uniform readout row. -/
@[expose] public section
noncomputable section
open Classical Real Set MeasureTheory Filter MirrorParity CircleFlowPath CircleTangentDrift
open CircleFiniteWidth.ReLUTubeProbability CircleFiniteWidth.ReLUExperiment
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.MirroredMoments
open CircleFiniteWidth.ReLUBulkExpectation CircleFiniteWidth.ReLUGridExpansion
open CircleFiniteWidth.ReLUFaceSamples CircleFiniteWidth.ReLUMirroredLocalization
namespace CircleFiniteWidth.ReLUGridMean

def retainedEntry {N m : ℕ} (u v : Fin N) (τ ρ : ℝ) (p₀ : State m) (g : Fin N→Fin m→ℝ) :=
  (∑ j, retained (circleInput N) ρ τ p₀ u v g (startGates p₀) j)/(m:ℝ)

def gridError {N m : ℕ} (u v : Fin N) (τ ρ : ℝ) (p₀ p : State m) (g : Fin N→Fin m→ℝ) :=
  gridGram τ p g u v-gridGram τ p₀ (startGates p₀) u v-retainedEntry u v τ ρ p₀ g

/-- Finite deterministic seed envelope, used without independence from the
event, gate choices, trained residual, or trajectory. -/
def envelope (N : ℕ) (C τ U ε ρ : ℝ) (p : Param) :=
  (C*ε^2*U^2)*(weight p)^4+2*(1+|τ|)*(2*ρ+ρ^2)*singleCost (circleInput N) ρ p+
    2*|τ| *doubleCost (circleInput N) ρ p

theorem envelope_integrable (N : ℕ) (C τ U ε ρ : ℝ) :
    Integrable (envelope N C τ U ε ρ) gaussianParam :=
  (((weight_integrable_pow 4).const_mul _).add ((single_integrable (circleInput N) ρ).const_mul _)).add
    ((double_integrable (circleInput N) ρ).const_mul _)

theorem envelope_nonneg (N : ℕ) {C ρ : ℝ} (hC : 0≤C) (hρ : 0≤ρ) (τ U ε : ℝ) (p : Param) :
    0≤envelope N C τ U ε ρ p := by
  unfold envelope
  have hs := positiveSingle (circleInput N) ρ p
  have hd := positiveDouble (circleInput N) ρ p
  positivity

/-- Expected seed envelope is of second order when the physical tube radius
is a fixed multiple of inverse root width. -/
theorem envelope_mean {N : ℕ} (ho : Odd N) {C R : ℝ} (hR : 0<R) (τ U : ℝ) :
    ∃ D δ : ℝ, 0<δ ∧ ∀ ε∈Ioc 0 δ, (∫ p, envelope N C τ U ε (R*ε) p ∂gaussianParam) ≤ D*ε^2 := by
  obtain ⟨K,hK,k⟩ := double_mean ho
  let E := ∫ p, energy p ∂gaussianParam
  let W := ∫ p, (weight p)^4 ∂gaussianParam
  refine ⟨C*U^2*W+6*(1+|τ|)*N*R^2*E+2*|τ| *N^2*K*R^2*E,min (1/R) (1/(sqrt K*R)),by positivity,?_⟩
  intro ε h
  have ρ := mul_pos hR h.1
  have sm : R*ε≤1 := by have := (le_div_iff₀ hR).mp (h.2.trans (min_le_left ..));linarith
  have sk := (le_div_iff₀ (mul_pos (sqrt_pos.mpr hK) hR)).mp (h.2.trans (min_le_right ..))
  have hsq : K*(R*ε)^2≤1 := by
    have H := pow_le_pow_left₀ (mul_nonneg h.1.le (mul_nonneg (sqrt_nonneg K) hR.le)) sk 2
    simp only [mul_pow,sq_sqrt hK.le,one_pow] at H
    linarith only [H]
  have H := k (R*ε) ρ hsq
  have S := single_mean (N:=N) ρ.le sm
  let x := circleInput N
  let w := fun p : Param => C*ε^2*U^2*(weight p)^4
  let s₁ := fun p => 2*(1+|τ|)*(2*(R*ε)+(R*ε)^2)*singleCost x (R*ε) p
  let s₂ := fun p => 2*|τ| *doubleCost x (R*ε) p
  have iw : Integrable w gaussianParam := (weight_integrable_pow 4).const_mul _
  have is₁ : Integrable s₁ gaussianParam := (single_integrable x _).const_mul _
  have is₂ : Integrable s₂ gaussianParam := (double_integrable x _).const_mul _
  change (∫ p, (w+s₁) p+s₂ p ∂gaussianParam) ≤ _
  rw [integral_add (iw.add is₁) is₂]
  change (∫ p, w p+s₁ p ∂gaussianParam)+(∫ p, s₂ p ∂gaussianParam) ≤ _
  rw [integral_add iw is₁]
  simp only [w,s₁,s₂,integral_const_mul,x,S]
  have q := mul_le_mul_of_nonneg_right sm ρ.le
  have s : 2*(R*ε)+(R*ε)^2 ≤ 3*(R*ε) := by linarith only [q]
  have sn : 0≤E := integral_nonneg energy_nonneg
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s (by positivity : 0≤2*(1+|τ|))) (show 0≤(N:ℝ)*(R*ε)*E by positivity)
  have b := mul_le_mul_of_nonneg_left H (show 0≤2*|τ| by positivity)
  dsimp only [W,E] at *
  linarith only [a,b]

private theorem gridError_sum {N L : ℕ} (hL : 0 < L) (u v : Fin N) (τ ρ : ℝ)
    (p₀ p : State (L+L)) (g : Fin N→Fin (L+L)→ℝ) :
    let x := circleInput N
    let g₀ := startGates p₀ (N:=N)
    let E := fun l => atom τ p p (x u) (x v) (g u) (g v) l-
      atom τ p₀ p₀ (x u) (x v) (g₀ u) (g₀ v) l-retained x ρ τ p₀ u v g g₀ l
    gridError u v τ ρ p₀ p g=(∑ j : Fin L, (E (particle j false)+E (particle j true)))/(L+L:ℝ) := by
  intro x g₀ E
  unfold gridError retainedEntry gridGram
  rw [entry_sum (by omega),entry_sum (by omega),←sub_div,←sub_div,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Fin.sum_univ_add,←Finset.sum_add_distrib]
  simp only [particle,Bool.false_eq_true,↓reduceIte,Nat.cast_add]
  rfl

/-- Physical per-entry remainder at a fixed bounded time on any localization
event. The common residual can depend on every sampled neuron. -/
theorem physical_path {N : ℕ} (τ : ℝ) :
    ∃ A C : ℝ, 0≤A ∧ 0≤C ∧ ∀ {L : ℕ} (_hL : 0 < L) {y : Fin N→ℝ} {T ε ρ U : ℝ} {z : Sample L}
      {Z : ℝ→State (L+L)}, IsFlow (circleInput N) y ε τ T Z → Z 0=initial z → 0≤T → 0≤ρ →
      (∀ t∈Icc 0 T, Tube ρ (Z 0) (Z t)) →
      residualArea (fun t => residual (circleInput N) y ε (Z t)) T ≤ U → |ε| *A*U≤1/2 →
      ∀ g : Fin N→Fin (L+L)→ℝ, gridGates (Z T) g → ∀ u v : Fin N,
      |gridError u v τ ρ (Z 0) (Z T) g|≤CircleSmoothStatic.empirical (envelope N C τ U ε ρ) z := by
  obtain ⟨A,C,hA,hC,b⟩ := pair_bound N τ
  refine ⟨A,C,hA,hC,?_⟩
  intro L hL y T ε ρ U z Z F init ht hρ tube area small g adm u v
  let x := circleInput N
  let g₀ := startGates (Z 0) (N:=N)
  let E := fun l => atom τ (Z T) (Z T) (x u) (x v) (g u) (g v) l-
      atom τ (Z 0) (Z 0) (x u) (x v) (g₀ u) (g₀ v) l-retained x ρ τ (Z 0) u v g g₀ l
  have hl := (Nat.cast_pos.mpr hL : 0<(L:ℝ))
  have U2 := pow_le_pow_left₀ (residualArea_nonneg _ ht) area 2
  have each (j : Fin L) : |E (particle j false)+E (particle j true)|≤envelope N C τ U ε ρ (z j) := by
    have hp : ReLUBulk.neuron (Z 0) (particle j false)=z j := by rw [init,particle_initial];rfl
    have hm : ReLUBulk.neuron (Z 0) (particle j true)=reflect (ReLUBulk.neuron (Z 0) (particle j false)) := by
      rw [hp,init,particle_initial];rfl
    have t := b F ht hρ _ _ hm grid_unit tube ((mul_le_mul_of_nonneg_left area (mul_nonneg (abs_nonneg _) hA)).trans small) g adm u v
    dsimp only at t
    rw [hp] at t
    apply t.trans
    have w := mul_le_mul_of_nonneg_left U2 (show 0≤C*(1+‖z j‖)^4*ε^2 by positivity)
    dsimp [envelope,weight]
    linarith only [w]
  rw [gridError_sum hL,abs_div,abs_of_pos (add_pos hl hl)]
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => each j))) (add_pos hl hl).le).trans
  change (∑ j, envelope N C τ U ε ρ (z j))/(L+L:ℝ) ≤ (L:ℝ)⁻¹*(∑ j, envelope N C τ U ε ρ (z j))
  rw [←div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ => envelope_nonneg N hC hρ _ _ _ _) hl (by linarith)

/-- Measurability of an actual entry remainder, for any measurable choices
of the initial state, current state and compatible gate matrix. -/
theorem measurable_error {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ} (u v : Fin N) (τ ρ : ℝ)
    {p z : Ω→State m} {g : Ω→Fin N→Fin m→ℝ} (mp : Measurable p) (mz : Measurable z) (mg : Measurable g) :
    Measurable (fun a => gridError u v τ ρ (p a) (z a) (g a)) := by
  let h := fun a => startGates (p a) (N:=N)
  have mh : Measurable h := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    change Measurable (fun a => if 0<pre (p a) j (circleInput N i) then (1:ℝ) else 0)
    apply Measurable.ite _ measurable_const measurable_const
    unfold pre
    apply measurableSet_lt <;> fun_prop
  have gram {w : Ω→State m} {a : Ω→Fin N→Fin m→ℝ} (mw : Measurable w) (ma : Measurable a) :
      Measurable (fun o => gridGram τ (w o) (a o) u v) := by
    unfold gridGram entry pair row pre
    fun_prop
  have marks (j : Fin m) : Measurable (fun a => (marked (circleInput N) ρ (ReLUBulk.neuron (p a) j)).card) := by
    simp only [marked,Finset.card_filter]
    apply Finset.measurable_fun_sum _ (fun i _ => ?_)
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurable_tube ρ (circleInput N i)).preimage (by dsimp only [ReLUBulk.neuron];fun_prop)
  change Measurable (fun a => gridGram τ (z a) (g a) u v-gridGram τ (p a) (h a) u v-
    (∑ j, retained (circleInput N) ρ τ (p a) u v (g a) (h a) j)/(m:ℝ))
  apply (Measurable.sub ((gram mz mg).sub (gram mp mh))) (Measurable.div_const _ _)
  apply Finset.measurable_fun_sum _ (fun j _ => ?_)
  unfold ReLUGridExpansion.retained
  apply Measurable.ite ((marks j) (measurableSet_singleton 1)) _ measurable_const
  fun_prop

open ReLUTypicalResidual ReLUUniformTracking ReLUTargetModes ReLUTubeMeasure

/-- One integrable cap on initial samples controls all grid entries, current
gates and observation times on the localized prefix. Its unconditional mean
is quadratic in the inverse root width. -/
theorem prefix_majorant {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (β H : ℝ) (_hH : 0≤H) (q : Bool) :
    let y := target N β
    let τ := SmoothBias.rate q
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ L : ℕ in atTop, ∃ cap : Sample L→ℝ,
      (∀ z, 0≤cap z) ∧ Integrable cap (law L) ∧ (∫ z, cap z ∂law L) ≤ D*(physicalScale L)^2 ∧
      (∀ z, |τ| *CircleSmoothStatic.empirical (doubleCost (circleInput N) (radius y L)) z ≤ cap z) ∧
      ∀ Z : Trajectories L, Physical y Z → ∀ z∈typicalSet y L, ∀ t∈Icc 0 H,
      ∀ g : Fin N→Fin (L+L)→ℝ, gridGates (Z q z t) g → ∀ u v : Fin N,
      |gridError u v τ (radius y L) (initial z) (Z q z t) g|≤cap z := by
  intro y τ
  obtain ⟨A,C,hA,hC,b⟩ := physical_path (N:=N) τ
  let U := H*(sqrt N*initialSize y)
  have RR : 0<radiusFactor y := by unfold radiusFactor;exact div_pos (by have := norm_nonneg (rmsCoordinates (-y));unfold initialSize;positivity) (contraction_pos (N:=N) (by omega))
  obtain ⟨D,δ,hδ,mean⟩ := envelope_mean (C:=C) ho RR τ U
  have kick := scale_limits
  have ne : ∀ᶠ L in atTop, |physicalScale L| *A*U ≤ 1/2 := by
    have l := (kick.2.1.abs.mul_const A).mul_const U
    exact l.eventually_le_const (by norm_num)
  refine ⟨max D 0,le_max_right _ _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),kick.1,kick.2.1.eventually_le_const hδ,ne,
    typical_localization hn ho y,raw_bounds hn ho β] with L hL hp sm small loc raw
  have eq : radius y L=radiusFactor y*physicalScale L := by rw [radius,←width_scale,CircleStrataDynamics.widthScale,one_div,div_eq_mul_inv]
  have hρ : 0≤radius y L := by rw [eq];positivity
  let f := envelope N C τ U (physicalScale L) (radius y L)
  have fi : Integrable f gaussianParam := envelope_integrable ..
  refine ⟨CircleSmoothStatic.empirical f, fun z => mul_nonneg (by positivity) (Finset.sum_nonneg
    (fun j _ => envelope_nonneg N hC hρ τ U _ (z j))), CircleSmoothStatic.empirical_integrable gaussianParam fi, ?_, ?_,?_⟩
  · change (∫ z, CircleSmoothStatic.empirical f z ∂CircleSmoothStatic.draws gaussianParam L) ≤ _
    rw [CircleSmoothStatic.empirical_mean gaussianParam hL fi]
    dsimp only [f]
    rw [eq]
    exact (mean _ ⟨hp,sm⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro z
    change |τ| *((L:ℝ)⁻¹*∑ j,doubleCost (circleInput N) (radius y L) (z j))≤(L:ℝ)⁻¹*∑ j,f (z j)
    rw [mul_left_comm,Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ?_)) (by positivity)
    dsimp only [f,envelope]
    have hs := positiveSingle (circleInput N) (radius y L) (z j)
    have hd := positiveDouble (circleInput N) (radius y L) (z j)
    have w : 0≤C*(physicalScale L)^2*U^2*(weight (z j))^4 := by positivity
    have a : 0≤2*(1+|τ|)*(2*radius y L+(radius y L)^2)*singleCost (circleInput N) (radius y L) (z j) := by positivity
    linarith only [w,a,mul_nonneg (abs_nonneg τ) hd]
  · intro Z P z hz t tt g gz u v
    have F := P.flow q z t tt.1
    rw [width_scale] at F
    have I := P.initial q z
    rw [←I]
    apply b hL F I tt.1 hρ _ _ small _ gz
    · exact (loc Z P z hz q t tt.1).tube
    · unfold residualArea
      have cr : ContinuousOn (fun s => residual (circleInput N) y (physicalScale L) (Z q z s)) (uIcc 0 t) :=
        continuousOn_pi.mpr (fun l => (residual_ac F l).continuousOn)
      have bound := intervalIntegral.integral_mono_on (μ:=volume) tt.1 cr.norm.intervalIntegrable
        (intervalIntegrable_const (c:=sqrt N*initialSize y)) (fun s h => by
          have a := (raw Z P z hz q s h.1).1
          rw [←width_scale];exact a)
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at bound
      exact bound.trans (mul_le_mul_of_nonneg_right tt.2 (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)))

/-- Uniform expected entrywise remainder on the genuine common localization
event for physical gradient flow, for every sample-measurable gate selection
obeying the live grid constraint almost surely. -/
theorem expected_grid {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (β H : ℝ) (_hH : 0≤H) (q : Bool) :
    let y := target N β
    let τ := SmoothBias.rate q
    ∃ D : ℝ, 0≤D ∧ ∀ᶠ L : ℕ in atTop, ∀ Z : Trajectories L, Physical y Z → ∀ t∈Icc 0 H,
    ∀ g : Sample L→Fin N→Fin (L+L)→ℝ, Measurable g →
    (∀ᵐ z ∂(law L).restrict (typicalSet y L), gridGates (Z q z t) (g z)) → ∀ u v : Fin N,
    (∫ z in typicalSet y L, |gridError u v τ (radius y L) (initial z) (Z q z t) (g z)| ∂law L) ≤ D*(physicalScale L)^2 := by
  intro y τ
  obtain ⟨A,C,hA,hC,b⟩ := physical_path (N:=N) τ
  let U := H*(sqrt N*initialSize y)
  have RR : 0<radiusFactor y := by unfold radiusFactor;exact div_pos (by have := norm_nonneg (rmsCoordinates (-y));unfold initialSize;positivity) (contraction_pos (N:=N) (by omega))
  obtain ⟨D,δ,hδ,mean⟩ := envelope_mean (C:=C) ho RR τ U
  have kick := scale_limits
  have ne : ∀ᶠ L in atTop, |physicalScale L| *A*U ≤ 1/2 := by
    have l := (kick.2.1.abs.mul_const A).mul_const U
    exact l.eventually_le_const (by norm_num)
  refine ⟨max D 0,le_max_right _ _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),kick.1,kick.2.1.eventually_le_const hδ,ne,
    typical_localization hn ho y,raw_bounds hn ho β] with L hL hp sm small loc raw
  intro Z P t tt g mg ag u v
  have eq : radius y L=radiusFactor y*physicalScale L := by rw [radius,←width_scale,CircleStrataDynamics.widthScale,one_div,div_eq_mul_inv]
  have hρ : 0≤radius y L := by rw [eq];positivity
  have m : Measurable (initial (L:=L)) := by
    have e : initial (L:=L) = fun z => Z q z 0 := funext (fun z => (P.initial q z).symm)
    rw [e];exact P.measurable_state q 0 le_rfl
  have mm := measurable_error u v τ (radius y L) m (P.measurable_state q t tt.1) mg
  have B : ∀ᵐ z ∂(law L).restrict (typicalSet y L), |gridError u v τ (radius y L) (initial z) (Z q z t) (g z)| ≤
      CircleSmoothStatic.empirical (envelope N C τ U (physicalScale L) (radius y L)) z := by
    filter_upwards [ae_restrict_mem (typicalSet_measurable y hL),ag] with z hz gz
    have F := P.flow q z t tt.1
    rw [width_scale] at F
    have I := P.initial q z
    rw [←I]
    apply b hL F I tt.1 hρ _ _ small _ gz
    · exact (loc Z P z hz q t tt.1).tube
    · unfold residualArea
      have cr : ContinuousOn (fun s => residual (circleInput N) y (physicalScale L) (Z q z s)) (uIcc 0 t) :=
        continuousOn_pi.mpr (fun l => (residual_ac F l).continuousOn)
      have bound := intervalIntegral.integral_mono_on (μ:=volume) tt.1 cr.norm.intervalIntegrable
        (intervalIntegrable_const (c:=sqrt N*initialSize y)) (fun s h => by
          have a := (raw Z P z hz q s h.1).1
          rw [←width_scale];exact a)
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at bound
      exact bound.trans (mul_le_mul_of_nonneg_right tt.2 (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)))
  have step := (mean_majorant hL _ mm.aestronglyMeasurable (envelope_integrable N C τ U _ _) (envelope_nonneg N hC hρ τ U _) B).2
  rw [eq] at step ⊢
  exact (step.trans (mean _ ⟨hp,sm⟩)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end CircleFiniteWidth.ReLUGridMean
