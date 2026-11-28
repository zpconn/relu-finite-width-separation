module
public import ReLUPreReleaseScores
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
import all MirrorParity
import all ReLUPreReleaseFaces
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

theorem raw_project (A : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    proj (gramOp A (rmsCoordinates u))=(∑ j,(A 1 j-A 2 j)*u j)/3 := by
  rw [proj_apply,gramOp_apply,gramOp_apply]
  change sqrt 3*((∑ j,A 1 j*(u j/sqrt (3:ℕ)))/(3:ℕ)-(∑ j,A 2 j*(u j/sqrt (3:ℕ)))/(3:ℕ))=_
  simp only [Nat.cast_ofNat,←mul_div_assoc,←Finset.sum_div,sub_mul,Finset.sum_sub_distrib]
  field_simp

private theorem sum_row (g h : Fin 3 → ℝ) (c t : ℝ) :
    (∑ j : Fin 3, (c*MirrorParity.dot (circleGrid 3 1) (circleGrid 3 j)*(g 1*g j-h 1*h j)-
      c*MirrorParity.dot (circleGrid 3 2) (circleGrid 3 j)*(g 2*g j-h 2*h j))*r j t)/3 =
      c*(contrastGate g t-contrastGate h t) := by
  simp only [contrastGate,rowAction,Fin.sum_univ_three];ring

private theorem sum_indicator (U : Finset (Fin 3)) (c : ℝ) :
    (∑ i : Fin 3, if U={i} then c else 0)=if U.card=1 then c else 0 := by
  by_cases h : U.card=1
  · obtain ⟨s,rfl⟩ := Finset.card_eq_one.mp h
    simp
  · have hz (i : Fin 3) : U≠{i} := by rintro rfl;simp at h
    simp [hz,h]

private theorem mirrorMarked {L : ℕ} (z : Sample L) (j : Fin L) (d : Bool) :
    marked (circleInput 3) (radius target L) (ReLUBulk.neuron (initial z) (particle j d)) =
      marked (circleInput 3) (radius target L) (z j) := by
  rw [particle_initial]
  unfold marked
  apply Finset.filter_congr
  intro i _
  change (|MirrorParity.dot (circleInput 3 i) (z j).2| ≤ _ * √((if d then -(z j).1 else (z j).1)^2+_)) ↔ _
  cases d <;> simp [ReLUTubeProbability.tube,ReLUTubeProbability.energy]

private theorem mirrorSquared {L : ℕ} (z : Sample L) (j : Fin L) (d : Bool) :
    (initial z (particle j d,0))^2=(z j).1^2 := by
  have h := congrArg Prod.fst (particle_initial z j d)
  change initial z (particle j d,0) = if d then -(z j).1 else (z j).1 at h
  rw [h];cases d <;> simp

private theorem atom_projection {L : ℕ} (d : Bool) (z : Sample L) (j : Fin L)
    (g : Fin 3→Fin (L+L)→ℝ) (t : ℝ) :
    let τ := (1/2:ℝ)
    let l := particleBySign j (z j).1 (!d)
    let R := fun u v => retained (circleInput 3) (radius target L) τ (initial z) u v g (startGates (initial z)) l
    (∑ v : Fin 3,(R 1 v-R 2 v)*r v t)/3 = τ*(z j).1^2*∑ i : Fin 3,scoreDensity i d z j g t := by
  intro τ l R
  have H (u v : Fin 3) : R u v =
      if (marked (circleInput 3) (radius target L) (z j)).card=1 then τ*(z j).1^2*
        MirrorParity.dot (circleGrid 3 u) (circleGrid 3 v)*(g u l*g v l-
        startGates (initial z) u l*startGates (initial z) v l) else 0 := by
    dsimp only [R,retained,l,particleBySign]
    rw [mirrorMarked,mirrorSquared]
    simp only [circleInput,circleGrid,CircleTangentDrift.dot,MirrorParity.dot,mul_comm]
  simp_rw [H]
  simp only [scoreDensity,sum_indicator]
  by_cases one : (marked (circleInput 3) (radius target L) (z j)).card=1
  · simp only [one,ite_true]
    exact sum_row (fun k => g k l) (fun k => startGates (initial z) k l) (τ*(z j).1^2) t
  · simp [one]

private theorem pair_sum {L : ℕ} (z : Sample L) (f : Fin (L+L)→ℝ) :
    (∑ l,f l)=∑ j : Fin L,∑ d : Bool,f (particleBySign j (z j).1 (!d)) := by
  rw [Fin.sum_univ_add,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : 0<(z j).1 <;> simp [particleBySign,mirrorBySign,particle,h,add_comm]

/-- At a fixed time the retained Gram projection is exactly the sum of the
oriented one-face gate scores over the independent pairs. -/
theorem retained_projection {L : ℕ} (z : Sample L) (g : Fin 3→Fin (L+L)→ℝ) (t : ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun u v => retainedEntry u v (1/2) (radius target L) (initial z) g
    proj (gramOp A (modeState (1/2) t)) =
      (L:ℝ)⁻¹*∑ j, ((1/2:ℝ)/2)*(z j).1^2*∑ i : Fin 3,∑ d : Bool,scoreDensity i d z j g t := by
  intro A
  let K (u v : Fin 3) (l : Fin (L+L)) := retained (circleInput 3) (radius target L) (1/2)
    (initial z) u v g (startGates (initial z)) l
  let action (l : Fin (L+L)) := (∑ v : Fin 3,(K 1 v l-K 2 v l)*r v t)/3
  have eq : proj (gramOp A (modeState (1/2) t))=(∑ l,action l)/(L+L:ℕ) := by
    rw [modeState,raw_project]
    change (∑ v : Fin 3,((∑ l,K 1 v l)/(L+L:ℕ)-(∑ l,K 2 v l)/(L+L:ℕ))*r v t)/3=_
    simp only [←sub_div,←Finset.sum_sub_distrib,div_mul_eq_mul_div,Finset.sum_mul,←Finset.sum_div,action]
    rw [Finset.sum_comm];ring
  rw [eq,pair_sum z]
  have each (j : Fin L) (d : Bool) : action (particleBySign j (z j).1 (!d)) =
      (1/2:ℝ)*(z j).1^2*∑ i : Fin 3,scoreDensity i d z j g t := atom_projection d z j g t
  simp_rw [each,←Finset.mul_sum]
  rw [Nat.cast_add,←two_mul]
  rw [div_eq_inv_mul,mul_inv_rev]
  rw [show (∑ j : Fin L,((1/2:ℝ)/2)*(z j).1^2*∑ i : Fin 3,∑ d : Bool,scoreDensity i d z j g t)=
    2⁻¹*∑ j : Fin L,(1/2:ℝ)*(z j).1^2*∑ d : Bool,∑ i : Fin 3,scoreDensity i d z j g t by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;rw [Finset.sum_comm];ring]
  ring

end CircleFiniteWidth.ReLUPreReleaseReduction
