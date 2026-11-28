module
public import SmoothCoercivity
public import CirclePositiveSpectrum
public import CircleInitializationConcentration
import all SmoothCoercivity
import all MirrorParity
import all CircleInitializationConcentration
import all CircleTangentDrift
import all CircleFlowPath
import Mathlib.Tactic

/-! Identify the Gaussian Gram used by the coercivity event with the actual
odd-grid spectrum at initialization for globally frozen ReLU gates. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Real MirrorParity CircleFiniteWidth.SmoothCoercivity
open CircleInitializationConcentration CircleGridSpectrum CircleTangentDrift
namespace CircleFiniteWidth.FrozenPopulation

/-- Coordinates of an actual independent Gaussian pair seed as a state with
one readout and two hidden coordinates. -/
@[expose] def split : Atom ≃ᵐ Param :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

theorem split_law : MeasurePreserving split atomLaw gaussianParam :=
  ((MeasurePreserving.id _).prod (measurePreserving_finTwoArrow _)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => gaussianReal 0 1) 0)

@[simp] theorem split_apply (z : Atom) : split z = (z 0,z 1,z 2) := rfl

theorem frozen_atom_identity {N : ℕ} (rate : Bool → ℝ) (x : Fin N → Plane)
    (q : Bool) (i j : Fin N) (z : Atom) :
    frozenAtom rate x (q,i,j) (split z) = weightedAtom (rate q) (x i) (x j) z / (N:ℝ) := by
  let input := fun k : Fin N => (x k).1*z 1+(x k).2*z 2
  have relu (s : ℝ) : actualGate s*s = max s 0 := by
    by_cases h : 0 < s
    · simp [actualGate,h,max_eq_left h.le]
    · simp [actualGate,h,max_eq_right (le_of_not_gt h)]
  change _ = (max (input i) 0 * max (input j) 0 +
    rate q*(z 0*z 0)*(actualGate (input i)*actualGate (input j))*CircleTangentDrift.dot (x i) (x j))/(N:ℝ)
  simp only [frozenAtom,kernel,frozen_slope]
  change (actualGate (input i)*input i*(actualGate (input j)*input j) +
    rate q*(z 0)^2*actualGate (input i)*actualGate (input j)*MirrorParity.dot (x i) (x j))/_
    = _
  rw [relu, relu]
  unfold MirrorParity.dot CircleTangentDrift.dot
  ring

theorem frozen_gram {N : ℕ} [NeZero N] (rate : Bool → ℝ) (q : Bool) (i j : Fin N) :
    population gaussianParam (frozenAtom rate (circleGrid N)) q i j =
      sampledMatrix (rate q) i j/(N:ℝ) := by
  unfold population
  rw [← split_law.integral_comp' (f := split) (fun p => frozenAtom rate (circleGrid N) (q,i,j) p)]
  simp_rw [frozen_atom_identity,integral_div]
  change CircleInitializationConcentration.populationGram N (rate q) i j / _ = _
  rw [populationGram_sampled]

theorem frozen_gap {N : ℕ} [NeZero N] (hN : 3 ≤ N) (hodd : Odd N)
    (rate : Bool → ℝ) (q : Bool) (hτ : 0 ≤ rate q) :
    Coercive (population gaussianParam (frozenAtom rate (circleGrid N)) q)
      ((rate q)/(Real.pi*N)^2) := by
  apply (coercive_gridOp_iff (fun i j => population gaussianParam (frozenAtom rate (circleGrid N)) q i j) _).2
  intro v
  have eq : gridOp (fun i j => population gaussianParam (frozenAtom rate (circleGrid N)) q i j)
      = gramOp (sampledMatrix (N := N) (rate q)) := by
    simp only [frozen_gram]
    rfl
  rw [eq]
  exact CirclePositiveSpectrum.coercive hN hodd (rate q) hτ v

end CircleFiniteWidth.FrozenPopulation
