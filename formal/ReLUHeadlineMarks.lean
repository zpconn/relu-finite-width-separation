module
public import ReLUCanonicalPrimitive
public import ReLUHeadlinePrefix
import all ReLUHeadlinePrefix
import all ReLUCanonicalPrimitive
import all ReLUGaussianFlux
import Mathlib.Tactic

/-! Exact link between the finite-network mark coordinates and the paired
finite-horizon coefficient used for the unconditional limit. -/
@[expose] public section
noncomputable section
open Real Filter MeasureTheory CircleFiniteMesh
open scoped Topology
namespace CircleFiniteWidth.ReLUHeadlineMarks
open ReLUHeadlinePrefix ReLUGaussianFlux ReLUTubeMeasure

/-- A single node's integral over the physical marks, including the 1/2
from total network width, before the fixed angular-row projection. -/
def markedNode {N : ℕ} {mixed : Bool} {τ : ℝ} (f : Mesh N mixed τ) (i : Fin N) (T : ℝ) :=
  density 0 * ∫ p, markFlux τ (fun o => prefixLabel (f i o) T) p ∂limitingMarks

theorem node_value {N : ℕ} {mixed : Bool} {τ : ℝ} (ht : 0<τ) (f : Mesh N mixed τ) (i : Fin N)
    (ha : 0<rate0 N τ) (hb : 0<rate1 N τ) {T : ℝ} (hT : 0≤T) :
    markedNode f i T = τ^2/(2*π)*(∑ o, ∫ t in (0:ℝ)..T, flux f i o t) := by
  rw [markedNode, markFlux_integral (F:=fun o => prefixLabel (f i o) T) τ ht
    (fun _ => prefixLabel_meas _ hT) (fun _ => prefixLabel_integrable _ ha hb hT)]
  rw [prefixLabel_value _ ha hb hT,prefixLabel_value _ ha hb hT,Fintype.sum_bool]
  unfold flux
  ring

theorem mark_sum_eq_singlePrefix {N : ℕ} {mixed : Bool} {τ : ℝ} (ht : 0<τ) (f : Mesh N mixed τ)
    (ha : 0<rate0 N τ) (hb : 0<rate1 N τ) {T : ℝ} (hT : 0≤T) :
    (N:ℝ)*((2+τ)/(π*π*rate0 N τ))*(∑ i, markedNode f i T)=singlePrefix f T := by
  simp_rw [node_value ht f _ ha hb hT]
  rw [←Finset.mul_sum]
  unfold singlePrefix scale
  ring

end CircleFiniteWidth.ReLUHeadlineMarks
