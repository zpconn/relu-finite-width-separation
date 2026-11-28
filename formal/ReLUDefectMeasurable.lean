module
public import ReLUPopulationReplacement
public import ReLUDriftReduction
import all ReLURadialAtom
import all ReLURadialMajorant
import all SmoothStaticAtom
import all ReLUProjectedDrift
import all ReLULocalization
import all ReLUPopulationReplacement
import Mathlib.Tactic

/-! Joint Borel representatives for the live physical and population-projected drifts.
Negative times are extended by the initial state. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real CircleTangentDrift CircleFlowPath Set MirrorParity
namespace CircleFiniteWidth.ReLUDefectMeasurable
open ReLUExperiment ReLUProjectedDrift ReLULocalization ReLUMirroredLocalization
open ReLUPopulationReplacement ReLURadialAtom ReLUTubeProbability
variable {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ}

private theorem operators_borel (hm : 0 < m) (τ : ℝ) {v : Ω → State m}
    {g : Ω → Fin N → Fin m → ℝ} (mv : Measurable v) (mg : Measurable g) :
    Measurable (fun x => (gramOp (gridGram τ (v x) (g x)), rowOp (populationRow τ (v x) (g x)))) := by
  change Measurable ((SmoothStaticAtom.assemble N) ∘ (fun x => (gridGram τ (v x) (g x),populationRow τ (v x) (g x))))
  apply Measurable.comp (SmoothStaticAtom.assemble N).continuous.measurable
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    simp only [gridGram,entry_sum hm,CircleTangentDrift.atom,pre]
    fun_prop
  · apply measurable_pi_iff.mpr
    intro i
    simp only [populationRow,meanEntry_eq hm,radialAtom,hiddenRadius,MirrorParity.dot]
    fun_prop

private theorem start_borel {v : Ω → State m} (mv : Measurable v) :
    Measurable (fun x => startGates (N:=N) (v x)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  unfold startGates actualGate pre
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const

private theorem inverse_borel : Measurable (ContinuousLinearMap.inverse : Op N → Op N) := by
  classical
  let S := {x : Op N | x.IsInvertible}
  have op : IsOpen S := ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hc : ContinuousOn (ContinuousLinearMap.inverse : Op N → Op N) S :=
    fun x (hx : x.IsInvertible) => (hx.contDiffAt_map_inverse (n:=1)).continuousAt.continuousWithinAt
  have eq : (ContinuousLinearMap.inverse : Op N → Op N) = S.piecewise ContinuousLinearMap.inverse (fun _ => 0) := by
    funext x
    by_cases hx : x∈S
    · simp [hx]
    · simp [hx, ContinuousLinearMap.inverse_of_not_isInvertible (show ¬x.IsInvertible from hx)]
  rw [eq]
  exact hc.measurable_piecewise continuous_const.continuousOn op.measurableSet

private theorem app {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {V : Ω → E →L[ℝ] F} {w : Ω → E} (mV : Measurable V) (mw : Measurable w) :
    Measurable (fun p => V p (w p)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (mV.prodMk mw)

theorem both {L : ℕ} [NeZero N] (hL : 0<L) {y : Fin N → ℝ} {Z : Trajectories L}
    (P : Physical y Z) (q : Bool) {g : GateFamily N L} (mg : Measurable (Function.uncurry (g q))) :
    Measurable (fun v : Sample L × ℝ => defect y (SmoothBias.rate q) (initial v.1)
      (ReLUGateSelection.extended Z q v.1 v.2) (g q v.1 v.2)) ∧
    Measurable (fun v : Sample L × ℝ => populationDefect y q (initial v.1)
      (ReLUGateSelection.extended Z q v.1 v.2) v.2 (g q v.1 v.2)) := by
  let τ := SmoothBias.rate q
  let s := fun v : Sample L × ℝ => initial v.1
  let z := fun v : Sample L × ℝ => ReLUGateSelection.extended Z q v.1 v.2
  have ms : Measurable s := (show Measurable (initial (L:=L)) from
    (SmoothNetworkExistence.mirror_continuous L).measurable.comp (SmoothReadout.sampleEquiv L).symm.measurable).comp measurable_fst
  have mz : Measurable z := ReLUGateSelection.extended_measurable P q
  have st := operators_borel (N:=N) (by omega : 0<L+L) τ ms (start_borel ms)
  have now := operators_borel (N:=N) (by omega : 0<L+L) τ mz mg
  have hA := now.fst.sub st.fst
  have hQ := now.snd.sub st.snd
  have inv := inverse_borel.comp st.fst
  have mr : Measurable (fun p => gridR y (z p)) := by
    have hr : Continuous (gridR (m:=L+L) y) := by
      unfold gridR rmsCoordinates CircleFlowPath.residual CircleFlowPath.output pre
      fun_prop
    exact hr.measurable.comp mz
  have mf : Measurable (fun p : Sample L × ℝ => reference (kernel N q) (rmsCoordinates (-y)) p.2) :=
    (CircleSmoothStatic.residual_contDiff _ _).continuous.measurable.comp measurable_snd
  constructor
  · have h := (app hQ mr).sub (app st.snd (app inv (app hA mr)))
    exact h
  · exact (app hQ mf).sub ((populationProjection N q).continuous.measurable.comp (app hA mf))

end CircleFiniteWidth.ReLUDefectMeasurable
