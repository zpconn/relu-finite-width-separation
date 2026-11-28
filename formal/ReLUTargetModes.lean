module
public import ReLUMirroredLocalization
public import ReLUFaceOrientation
import all KappaPathTrace
import all KappaLargeGrid
public import KappaConstLimit
public import CircleFirstCosineReference
import all NGridIdentification
import all FiniteKappaMesh
import all CircleFirstCosineReference
import all CircleKernelIdentification
import all CircleGridSpectrum
import all CircleTangentDrift
import all KappaPositive
import all SmoothStaticTaylor
import Mathlib.Tactic

/-! The same population operator that controls the coupled mirrored ReLU dynamics
has the constant and first cosine modes of the physical circle mesh. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set CircleFiniteMesh CircleTangentDrift CircleGridSpectrum CircleKappa
open scoped Topology
namespace CircleFiniteWidth.ReLUTargetModes
open ReLULocalization ReLUMirroredLocalization

def target (N : ℕ) (β : ℝ) (i : Fin N) := 1+β*cos (angle N i)
def raw (N : ℕ) (τ β t : ℝ) (i : Fin N) :=
  -decay (rate0 N τ) t-β*cos (angle N i)*decay (rate1 N τ) t

theorem target_mean {N : ℕ} (hn : 3≤N) (β : ℝ) : (∑ i,target N β i)/(N:ℝ)=1 := by
  have n : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  simp only [target,Finset.sum_add_distrib,←Finset.mul_sum,physical_cosine,(CircleFirstCosineReference.cosine_sums hn).1,
    mul_zero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,div_self n]

theorem eigenmodes {N : ℕ} [NeZero N] {τ : ℝ} (ht : 0≤τ) (hu : τ≤2) (A B : ℝ) (i : Fin N) :
    (∑ j,sampledMatrix τ i j*(A+B*cos (angle N j)))/(N:ℝ) =
      A*rate0 N τ+B*rate1 N τ*cos (angle N i) := by
  have hn : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  have symm (j : Fin N) : sampledMatrix τ i j=sampledMatrix τ j i := by
    rw [sampledMatrix_cartesian,sampledMatrix_cartesian,CircleKernelIdentification.cartesian_kernel_isotropic,
      CircleKernelIdentification.cartesian_kernel_isotropic,abs_sub_comm]
  have constant : (∑ j,sampledMatrix τ i j)/(N:ℝ)=rate0 N τ := by
    simp_rw [symm]
    exact (sampled_column τ ht hu i).trans (by simpa [CircleKappaSpectrumLimit.aliasRate] using (rate0_alias hn ht hu).symm)
  have first : (∑ j,sampledMatrix τ i j*cos (angle N j))/(N:ℝ)=rate1 N τ*cos (angle N i) := by
    simp only [physical_cosine,rate1_alias hn ht hu]
    simpa [CircleFirstCosineReference.firstEigen,CircleKappaSpectrumLimit.aliasRate] using CircleFirstCosineReference.cosine_eigen τ ht hu i
  have e (j : Fin N) : sampledMatrix τ i j*(A+B*cos (angle N j)) =
      A*sampledMatrix τ i j+B*(sampledMatrix τ i j*cos (angle N j)) := by ring
  simp only [e,Finset.sum_add_distrib,←Finset.mul_sum,add_div,mul_div_assoc,constant,first]
  ring

/-- The explicit raw residual solves the sampled operator equation in exactly the
RMS coordinates used for the coupled network, including the target sign. -/
theorem raw_deriv {N : ℕ} [NeZero N] (q : Bool) (β t : ℝ) :
    HasDerivAt (fun s => rmsCoordinates (raw N (SmoothBias.rate q) β s))
      (-(kernel N q (rmsCoordinates (raw N (SmoothBias.rate q) β t)))) t := by
  let τ := SmoothBias.rate q
  let a := rate0 N τ
  let b := rate1 N τ
  let v := fun i : Fin N => a*decay a t+β*cos (angle N i)*(b*decay b t)
  have hτ := (SmoothBias.rate_pos q).le
  have upper : τ≤2 := by cases q <;> norm_num [τ,SmoothBias.rate]
  have D (c : ℝ) : HasDerivAt (decay c) (-c*decay c t) t := by
    unfold decay;convert ((hasDerivAt_id t).const_mul (-c)).exp using 1 <;> simp [mul_comm]
  have d (i : Fin N) : HasDerivAt (fun s => raw N τ β s i) (v i) t := by
    apply ((D a).neg.sub ((D b).const_mul (β*cos (angle N i)))).congr_deriv
    dsimp [v];ring
  apply (CircleTangentDrift.rms_deriv d).congr_deriv
  ext i
  rw [PiLp.neg_apply,kernel,gramOp_apply]
  change v i/√N = -((∑ j,sampledMatrix τ i j*(raw N τ β t j/√N))/N)
  simp_rw [←mul_div_assoc]
  rw [←Finset.sum_div,div_right_comm]
  have form (j : Fin N) : raw N τ β t j = -decay a t+(-β*decay b t)*cos (angle N j) := by dsimp [raw,a,b];ring
  simp_rw [form]
  rw [eigenmodes hτ upper]
  dsimp [v,a,b];ring

theorem raw_zero (N : ℕ) (τ β : ℝ) : raw N τ β 0= -target N β := by
  funext i
  simp [raw,target,decay];ring

/-- Identification of the actual population semigroup, at all real times, for any
cosine amplitude. The two headline cases specialize to β=0 and β=1. -/
theorem reference_eq {N : ℕ} [NeZero N] (q : Bool) (β : ℝ) :
    reference (kernel N q) (rmsCoordinates (-target N β)) =
      fun t => rmsCoordinates (raw N (SmoothBias.rate q) β t) := by
  let K := kernel N q
  apply ODE_solution_unique_univ (s:=fun _ => univ) (t₀:=0) (v:=fun _ v => -(K v))
    (fun _ => (-K).lipschitzWith.lipschitzOnWith)
  · exact fun t => ⟨CircleSmoothStatic.residual_deriv _ _ t,mem_univ _⟩
  · exact fun t => ⟨raw_deriv q β t,mem_univ _⟩
  · rw [raw_zero]; exact CircleSmoothStatic.residual_zero _ _


/-- The actual off-node ambient normal velocity of these modes and its active-side
increment agree with the scalar interface velocities at every oriented node. -/
theorem physical_sides {N : ℕ} (hn : 3≤N) (ho : Odd N) (τ β t : ℝ) (i : Fin N) (d : Bool) :
    let r := raw N τ β t
    let u := ReLUFacePrimitive.ambient (CircleFlowPath.circleInput N) i (ReLUFaceOrientation.tangentGate i d) r
    u=CircleKappaLargeGrid.leftV N (rate0 N τ) (rate1 N τ) (β*cos (angle N i)) (β*speed N i d) t ∧
    u+(-r i/N)=CircleKappaLargeGrid.rightV N (rate0 N τ) (rate1 N τ) (β*cos (angle N i)) (β*speed N i d) t := by
  let r := raw N τ β t
  have e : (fun l : Fin N => -(decay (rate0 N τ) t+β*decay (rate1 N τ) t*cos (angle N l))) = r := by
    funext l;unfold r raw;ring
  have a := ReLUFaceOrientation.mixed_velocity hn ho i d (decay (rate0 N τ) t) (β*decay (rate1 N τ) t)
  dsimp only at a ⊢
  rw [e] at a
  have ei := congrFun e i
  rw [ei] at a
  have j : -r i/N=CircleKappaLargeGrid.selfVelocity N (rate0 N τ) (rate1 N τ) (β*cos (angle N i)) t := by
    unfold r raw CircleKappaLargeGrid.selfVelocity;ring
  rw [j] at a
  change ReLUFacePrimitive.ambient _ _ _ r=_ ∧ ReLUFacePrimitive.ambient _ _ _ r+(-r i/N)=_
  rw [j,CircleKappaLargeGrid.leftV,CircleKappaLargeGrid.rightV]
  constructor <;> linarith only [a,show β*decay (rate1 N τ) t*speed N i d=β*speed N i d*decay (rate1 N τ) t by ring]

end CircleFiniteWidth.ReLUTargetModes
