module
public import ReLUPreReleaseError
public import ReLUPreReleasePrimitive
public import ReLUGridMean
public import ReLUProjectedDrift
public import ReLUGateSelection
import all CircleTangentDrift
import all ReLUGridMean
import all SmoothEnergy
import all ReLUFaceSamples
import all ReLUBulkExpectation
import all CircleFlowPath
import Mathlib.Tactic

/-! Reduction of the interacting pre-release source to the one-face particle
rows at a fixed positive horizon. -/
@[expose] public section
noncomputable section
open Classical Real MeasureTheory Set Filter CircleFlowPath CircleTangentDrift MirrorParity
open scoped Topology
namespace CircleFiniteWidth.ReLUPreReleaseReduction
open ReLUPreRelease ReLUPreReleaseFaces ReLUExperiment ReLUMirroredLocalization ReLULocalization
open ReLUFaceSamples ReLUBulkExpectation ReLUGridExpansion ReLUGridMean

/-- Difference of the two raw physical rows of the normalized hidden gate
Gram, applied to the deterministic pre-release mixed-label residual. -/
def contrastGate (g : Fin 3 → ℝ) (t : ℝ) :=
  rowAction g (fun k => r k t) 1 - rowAction g (fun k => r k t) 2

def scoreDensity {L : ℕ} (i : Fin 3) (d : Bool) (z : Sample L) (j : Fin L)
    (g : Fin 3 → Fin (L+L) → ℝ) (t : ℝ) :=
  let l := particleBySign j (z j).1 (!d)
  if marked (circleInput 3) (radius target L) (z j)={i} then
    contrastGate (fun k => g k l) t-contrastGate (fun k => startGates (initial z) k l) t
  else 0

/-- Single-neuron gate score before the external readout-square factor.
Here d=true designates the branch with positive initial readout. -/
def score {L : ℕ} (i : Fin 3) (d : Bool) (z : Sample L) (j : Fin L)
    (G : ℝ → Fin 3 → Fin (L+L) → ℝ) :=
  ∫ t in 0..T,W t*scoreDensity i d z j (G t) t

def scoreSum {L : ℕ} (z : Sample L) (G : ℝ → Fin 3 → Fin (L+L) → ℝ) :=
  (L:ℝ)⁻¹*∑ j, ((1/2:ℝ)/2)*(z j).1^2*∑ i : Fin 3, ∑ d : Bool,score i d z j G


end CircleFiniteWidth.ReLUPreReleaseReduction
