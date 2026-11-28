module
public import ReLUPreReleaseStrip
public import ReLUPreReleaseScores
import all ReLUFacePhysical
import all ReLUFaceSampleWindows
import all ReLUFaceOrientation
import all ReLUFacePrimitive
import all ReLUFaceSamples
import all ReLUPreReleaseSymmetry
import all ReLUPreReleasePrimitive
import all ReLUPreReleaseFaces
import all ReLUPreReleaseSample
import all ReLUTypicalResidual
import all CircleTangentDrift
import all CircleFlowPath
import all NGridIdentification
import Mathlib.Tactic

/-! A compatible Borel Cartesian gate yields the derivative of the very
particle appearing in the empirical hidden Gram, including on a contact. -/
@[expose] public section
noncomputable section
open Filter Real Set MeasureTheory CircleFlowPath CircleTangentDrift CircleFiniteMesh CircleKink
open CircleReLUFaceStability CircleStrataDynamics
open scoped Topology
namespace CircleFiniteWidth.ReLUPreReleaseSelected
open ReLUExperiment ReLUTubeMeasure ReLUFaceSamples ReLUFaceOrientation ReLUFacePrimitive
open ReLUPreReleaseFaces ReLUPreReleaseSample ReLUPreReleaseStrip ReLUPreReleaseReduction
open ReLUUniformTracking ReLUMirroredLocalization ReLUTypicalResidual ReLUFaceSampleWindows
open ReLUProjectedDrift ReLUBulkExpectation

private theorem hT : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le

theorem active (i l : Fin 3) (o : Bool) : tangentGate i o l=if l=neighbor i o then 1 else 0 := by
  have he : threeNeighbor i o=neighbor i o := by fin_cases i <;> cases o <;> decide
  simp only [tangentGate,actualGate,ReLUFaceOrientation.sign,(three_active i l o).1,he]

theorem ambient_form (i k : Fin 3) (ik : i≠k) (g : Fin 3→ℝ)
    (off : ∀ l,l≠i → g l=if l=k then 1 else 0) (t : ℝ) :
    ambient (circleInput 3) i g (fun l => r l t)=r k t/6 := by
  unfold ambient
  have drop : (∑ l∈Finset.univ.erase i,r l t*(g l*CircleStrataDynamics.dot (circleInput 3 l) (circleInput 3 i)))=
      r k t * (-1/2) := by
    rw [Finset.sum_eq_single k]
    · rw [off k ik.symm,ite_eq_left rfl,one_mul]
      change _ * MirrorParity.dot (MirrorParity.circleGrid 3 i) (MirrorParity.circleGrid 3 k)=_
      rw [dot_nodes,ite_eq_right ik]
    · intro l hl ne;rw [off l (Finset.ne_of_mem_erase hl),ite_eq_right ne,zero_mul,mul_zero]
    · simp [ik.symm]
  rw [drop];norm_num;ring

theorem budget_raw (t : ℝ) : ReLUTargetModes.raw 3 (SmoothBias.rate false) 1 t=fun l => r l t := by
  funext l
  simp only [ReLUTargetModes.raw,SmoothBias.rate,Bool.false_eq_true,↓reduceIte,one_mul,(n3_rates _).1,(n3_rates _).2]
  change -rexp (-a*t)-cos (angle 3 l)*rexp (-b*t) = -rexp (-a*t)-rexp (-b*t)*cos (angle 3 l)
  ring

theorem mark_first {L : ℕ} (θ : ℝ) (z : Sample L) (j : Fin L) : (mark θ z j).1.1=(z j).1 := rfl

theorem tracked_row {L : ℕ} (i : Fin 3) (d : Bool) {Z : Trajectories L} (P : Physical y Z)
    (z : Sample L) (j : Fin L) {p : Marks} (hm : mark (angle 3 i) z j=p) (ha : p.1.1≠0)
    (G : ℝ→Fin 3→Fin (L+L)→ℝ) (rep : Represents y (SmoothBias.rate false) (Z false z) G)
    (σ : marked (circleInput 3) (radius ReLUPreRelease.target L) (z j)={i})
    (tube : ∀ t∈uIcc 0 T,Tube (radius y L) (Z false z 0) (Z false z t))
    (off : ∀ l : Fin 3,l≠i →
      let j' := particleBySign j p.1.1 (!d)
      max (radius y L*length (initial z) j') |pre (initial z) j' (circleInput 3 i)|
        < |pre (initial z) j' (circleInput 3 l)|)
    (err : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      let J := particleBySign j p.1.1 (!d)
      let R := residual (circleInput 3) y (widthScale (L+L)) (Z false z t)
      ((radius y L*length (Z false z 0) J)/|Z false z 0 (J,0)|)*‖R‖+
        ‖R-ReLUTargetModes.raw 3 (SmoothBias.rate false) 1 t‖≤windowBudget (N:=3) 1 (Z false z 0) J) :
    let J := particleBySign j p.1.1 (!d)
    let k := offNode i p
    let O := orbit i false Z z j p.1.1 (!d)
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      scoreDensity i d z j (G t) t=rowChange i k (r i t) (r k t) (initGate p) (G t i J) ∧
      GateAt (O t) (G t i J) ∧ DifferentiableAt ℝ O t ∧
      |deriv O t-sg d*(r k t/6-G t i J*r i t/3)|≤windowBudget (N:=3) 1 (Z false z 0) J := by
  intro J k O
  let F := P.flow false z T hT
  have hL : 0<L := (Nat.zero_le j.val).trans_lt j.isLt
  have he : 0<widthScale (L+L) := by unfold widthScale; positivity
  have init := P.initial false z
  have mr := signed_readout i z j (!d) hm
  have signum : Z false z 0 (J,0)=sg d*|p.1.1| := by rw [init]; cases d <;> exact mr
  have nz : Z false z 0 (J,0)≠0 := by rw [signum];cases d <;> simp [sg,ha]
  have sa : Z false z 0 (J,0)/|Z false z 0 (J,0)|=sg d := by
    rw [signum,abs_mul,signs,one_mul,abs_abs,mul_div_cancel_right₀ _ (abs_ne_zero.mpr ha)]
  have offs (l : Fin 3) (hl : l≠i) : radius y L*length (Z false z 0) J < |pre (Z false z 0) J (circleInput 3 l)| := by
    rw [init];exact (le_max_left ..).trans_lt (off l hl)
  let g0 := fun l => actualGate (pre (Z false z 0) J (circleInput 3 l))
  have mask (l) (hl : l≠i) : g0 l=if l=k then 1 else 0 := by
    dsimp only [g0];rw [init]
    exact (off_orientation i z j (mirrorBySign p.1.1 (!d)) hm off l hl).trans (active i l _)
  have gi : g0 i=initGate p := by
    dsimp only [g0];rw [init];dsimp only [J,particleBySign];rw [(mark_geometry i z j (mirrorBySign p.1.1 (!d)) hm).2.2.1]
    have pos : 0<physicalScale L := by unfold physicalScale;positivity
    simp only [actualGate,initGate,mul_pos_iff_of_pos_left pos]
  have iz : (fun l => startGates (initial z) l J)=singleGate i k (initGate p) := by
    funext l;by_cases hl : l=i
    · subst l;simpa [startGates,singleGate,←init,g0] using gi
    · simpa only [g0,startGates,singleGate,ite_eq_right hl,←init] using mask l hl
  have pa : (z j).1=p.1.1 := (mark_first _ _ _).symm.trans (congrArg (fun x : Marks => x.1.1) hm)
  have df := ae_all_iff.mpr fun q => (F.ac q).ae_differentiableAt
  filter_upwards [ae_restrict_of_ae rep,ae_restrict_of_ae df,err,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t rG hd herr ht
  have huv : t∈uIcc 0 T := by rw [uIcc_of_le hT];exact ⟨ht.1.le,ht.2⟩
  obtain ⟨ag,vg⟩ := rG ht.1
  have hmask : (fun l => G t l J)=singleGate i k (G t i J) := by
    funext l;by_cases hl : l=i
    · subst l;simp [singleGate]
    · exact (off_gate (CircleTangentDrift.grid_unit l) (tube t huv) (offs l hl) (ag l J)).trans (by simpa [singleGate,hl] using mask l hl)
  have gr := fun q => (hd q huv).hasDerivAt
  have compat (q) := (gr q).congr_deriv (congrFun vg q)
  obtain ⟨e,gate,der,bd⟩ := selected_face_step he (SmoothBias.rate_pos false) i J nz
    (by rw [node_dot,sub_self,cos_zero]) CircleTangentDrift.grid_unit
    (fun l => by rw [node_dot];exact abs_cos_le_one _) (tube t huv) offs (fun t l => r l t) (G t) ag compat
  have ids := single_row_difference i k (neighbor_other i _) (initGate p) (G t i J) (fun l => r l t)
  refine ⟨?_,gate,der.differentiableAt,?_⟩
  · simp only [scoreDensity,σ,pa,contrastGate,↓reduceIte]
    rw [show particleBySign j p.1.1 (!d)=J from rfl,hmask,iz]
    exact ids
  · rw [show deriv O t=_ from der.deriv,sa,ambient_form i k (neighbor_other i _) g0 mask]
    rw [show sg d*(r k t/6+(-r i t/(3:ℕ))*(G t i J))+e-sg d*(r k t/6-G t i J*r i t/3)=e by norm_num;ring]
    apply bd.trans
    simpa only [budget_raw] using herr

end CircleFiniteWidth.ReLUPreReleaseSelected
