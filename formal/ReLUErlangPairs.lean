module
public import ReLUErlang
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
import all ReLUErlang
import Mathlib.Tactic

/-! Explicit iid exponential grouping of the sector readouts. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace CircleFiniteWidth.ReLUErlang

theorem pair_exponential : (reads (Fin 2)).map squares = expMeasure (1/2) := by
  simpa [expMeasure] using squares_law (ι:=Fin 2) (k:=1) (by decide) (by simp)

def grouped (k : ℕ) := Measure.pi (fun _ : Fin k => reads (Fin 2))
def blocks {k : ℕ} (x : Fin k → Fin 2 → ℝ) (i : Fin k) := squares (x i)

theorem grouped_exponentials (k : ℕ) :
    iIndepFun (fun (i : Fin k) x => blocks x i) (grouped k) ∧
    (grouped k).map blocks = Measure.pi (fun _ : Fin k => expMeasure (1/2)) := by
  let : IsProbabilityMeasure (reads (Fin 2)) := (inferInstance : IsProbabilityMeasure (Measure.pi _))
  have m : Measurable (@squares (Fin 2) _) := by unfold squares;fun_prop
  have ind : iIndepFun (fun (i : Fin k) x => blocks x i) (grouped k) :=
    iIndepFun_pi (μ:=fun _ : Fin k => reads (Fin 2)) (X:=fun _ => squares) fun _ => m.aemeasurable
  refine ⟨ind,?_⟩
  have dp := ind.map_fun_eq_pi_map (fun i => (m.comp (measurable_pi_apply i)).aemeasurable)
  have marginal (i : Fin k) : (grouped k).map (fun x => blocks x i)=expMeasure (1/2) := by
    change (grouped k).map (squares ∘ Function.eval i) = _
    rw [←Measure.map_map m (measurable_pi_apply i)]
    change ((Measure.pi (fun _ : Fin k => reads (Fin 2))).map (Function.eval i)).map squares = _
    rw [(measurePreserving_eval (fun _ : Fin k => reads (Fin 2)) i).map_eq,pair_exponential]
  change (grouped k).map blocks = Measure.pi (fun i => (grouped k).map (fun x => blocks x i)) at dp
  simpa only [marginal] using dp

end CircleFiniteWidth.ReLUErlang
