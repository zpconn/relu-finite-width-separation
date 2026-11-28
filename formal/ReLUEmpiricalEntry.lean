module
public import ReLUStaticCentering
import all ReLUExperiment
import all SmoothStaticAtom
import all CircleInitializationConcentration
import all CircleTangentDrift
import all SmoothReadout
import Mathlib.Tactic

/-! Entrywise same-seed identity for arbitrary pairs of query directions. -/
@[expose] public section
noncomputable section
open Real CircleFlowPath CircleTangentDrift CircleInitializationConcentration CircleEscapeBridge
open Set MeasureTheory Filter MirrorParity
open scoped Topology
namespace CircleFiniteWidth.ReLUProjectedDrift
open ReLUExperiment SmoothStaticAtom SmoothCoercivity ReLUTubeProbability

theorem live_entry {L : ℕ} (hL : 0<L) (τ : ℝ) (x y : Plane) (s : Sample L) :
    entry τ (initial s) (initial s) x y
      (fun j => actualGate (pre (initial s) j x)) (fun j => actualGate (pre (initial s) j y)) =
      (L:ℝ)⁻¹ * ∑ j,raw .frozen τ (s j) x y := by
  let w := (SmoothReadout.sampleEquiv L).symm s
  have eq (j : Fin L) : FrozenPopulation.split (fun k => w (j,k))=s j :=
    congrFun ((SmoothReadout.sampleEquiv L).apply_symm_apply s) j
  rw [weightedAtom_initial (by omega)]
  change sampleAverage _ (SmoothEnergy.mirror w)=_
  rw [mirror_average w (weightedAtom τ x y) (fun u => by simp [weightedAtom,reflectAtom])]
  unfold sampleAverage
  simp_rw [←live_raw,eq]

end CircleFiniteWidth.ReLUProjectedDrift
