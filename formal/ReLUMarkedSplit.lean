module
public import ReLUSplitEvent
import all ReLUFaceSamples
import all ReLUFaceSampleWindows
import all ReLUSplitEvent
import all ReLUPhysicalRoots
import all ReLUResonanceRelease
import all ReLUPreRelease
import all NGridIdentification
import all CircleFlowPath
import all CircleTangentDrift
import Mathlib.Tactic

/-! The actual negative-readout particle on a resonant one-face strip has the
split velocity fields and the vanishing outgoing magnitude error. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleFlowPath CircleTangentDrift CircleReLUFaceStability CircleStrataDynamics
open scoped Topology
namespace CircleFiniteWidth.ReLUSplitEvent
open ReLULocalization ReLUPhysicalRoots ReLUResonanceRelease ReLURootConfiguration ReLUExperiment ReLUUniformTracking
open ReLUTubeMeasure ReLUFaceSamples ReLUFaceSampleWindows ReLUMirroredLocalization ReLUFaceOrientation

abbrev multiplier {L : ℕ} (Z : Trajectories L) (z : Sample L) (j : Fin L) (A t : ℝ) :=
  Z false z t (particleBySign j A true,0)/(6*|A|)

abbrev exactLeft {L : ℕ} (l : Fin 3) (Z : Trajectories L) (z : Sample L) (j : Fin L) (A t : ℝ) :=
  multiplier Z z j A t * leftSignal l Z z t

abbrev exactRight {L : ℕ} (i l : Fin 3) (Z : Trajectories L) (z : Sample L) (j : Fin L) (A t : ℝ) :=
  -(multiplier Z z j A t * rightSignal i l Z z t)

theorem center_neighbor {i : Fin 3} {d : Bool} (h : CircleFiniteMesh.speed 3 i d=0) :
    Resonant i (CircleFiniteMesh.threeNeighbor i d) := by
  rw [(CircleFiniteMesh.n3_geometry i d).2] at h
  cases d <;> fin_cases i <;> norm_num [CircleFiniteMesh.threeClass,CircleFiniteMesh.threeNeighbor,Fin.neg_def,Resonant] at *

theorem center_gates {i l : Fin 3} {d : Bool} (res : Resonant i l) (neighbor : l=CircleFiniteMesh.threeNeighbor i d) :
    tangentGate i d 0=0 ∧ tangentGate i d l=1 := by
  have neq : (0:Fin 3)≠l := by rcases res with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have no := (CircleFiniteMesh.three_active i 0 d).1.not.mpr (fun e => neq (e.trans neighbor.symm))
  have yes := (CircleFiniteMesh.three_active i l d).1.mpr neighbor
  exact ⟨ite_eq_right no,ite_eq_left yes⟩

/-- On every subsequence retaining the common good event, a fixed nondegenerate
mark supplies two split roots converging to the population root and a uniformly
accurate reference magnitude, for the exact selected finite-network branch. -/
theorem marked_split {i : Fin 3} {H δ : ℝ} (hH : T<H) (hδ : 0<δ)
    (w : ℕ→ℕ) (hw : Tendsto w atTop atTop) (Z : (k : ℕ)→Trajectories (w k))
    (phys : ∀ k,Physical (ReLUTargetModes.target 3 1) (Z k))
    (z : (k : ℕ)→Sample (w k)) (good : ∀ k,z k∈typicalSet (ReLUTargetModes.target 3 1) (w k))
    (j : (k : ℕ)→Fin (w k)) {markPt : Marks}
    (marked : ∀ k,mark (CircleFiniteMesh.angle 3 i) (z k) (j k)=markPt)
    (ha : markPt.1.1≠0) (hb : markPt.1.2≠0)
    (center : CircleFiniteMesh.speed 3 i (decide (0 < markPt.1.2))=0)
    (separated : ∀ k,z k∉rootEvent δ i (CircleFiniteMesh.threeNeighbor i (decide (0 < markPt.1.2))) (Z k)) :
    let l := CircleFiniteMesh.threeNeighbor i (decide (0 < markPt.1.2))
    let L := fun k => exactLeft l (Z k) (z k) (j k) markPt.1.1
    let U := fun k => exactRight i l (Z k) (z k) (j k) markPt.1.1
    let X := fun k => orbit i false (Z k) (z k) (j k) markPt.1.1 true
    ∃ u D : ℕ→ℝ, Tendsto u atTop (𝓝 0) ∧ Tendsto D atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∃ p q : ℝ, |p-T| ≤ u k ∧ |q-T| ≤ u k ∧
        Window (L k) (U k) (X k) 0 H 0 ∧ ReLUSymmetricRelease.SplitFields (ReLUImmediate.w a b) (L k) (U k) p q H 3 (D k) := by
  intro l L U X
  let P := markPt
  let J := fun k => particleBySign (j k) P.1.1 true
  let y := ReLUPreRelease.target
  have PZ (k : ℕ) : Physical y (Z k) := by unfold y;rw [←target_eq];exact phys k
  have gz (k : ℕ) : z k∈typicalSet y (w k) := by unfold y;rw [←target_eq];exact good k
  have pair : Resonant i l := center_neighbor center
  obtain ⟨d,K,B,m,_,lo,hi,_,_,le,ri,rs⟩ := roots_on_event pair hδ hH
  let ξ := fun k => radius y (w k)*√(P.1.1^2+P.1.2^2+(physicalScale (w k)*P.2)^2)/(6*|P.1.1|)
  have rho : Tendsto (fun k => radius y (w k)) atTop (𝓝 0) :=
    (show Tendsto (radius y) atTop (𝓝 0) from tendsto_const_nhds.div_atTop widthRoot_infty).comp hw
  have xc : Tendsto ξ atTop (𝓝 0) := by
    simpa only [ξ,zero_mul,zero_div] using (rho.mul (marked_length_limit w hw P)).div_const (6*|P.1.1|)
  let err := fun k => residualError (w k)
  have he : Tendsto err atTop (𝓝 0) := error_zero.comp hw
  refine ⟨fun k => B*err k,fun k => K*err k+2*ξ k,by simpa using he.const_mul B,
    by simpa using (he.const_mul K).add (xc.const_mul 2),?_⟩
  have off := other_nodes (by decide : Odd 3) i w hw z j marked hb _ rho (mirrorBySign P.1.1 true)
  filter_upwards [hw.eventually rs,hw.eventually (typical_localization (by decide : 3≤3) (by decide) y),
    xc.eventually_lt_const (by norm_num : (0:ℝ)<1/12),off,hw.eventually (eventually_gt_atTop (0:ℕ))]
    with k root loc small outside hL
  obtain ⟨⟨root⟩,close,small1,small2⟩ := root (Z k) (PZ k) (z k) (gz k) (separated k)
  refine ⟨root.p,root.q,root.perr,root.qerr,?_⟩
  have h0 := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le.trans hH.le
  let path := Z k false (z k)
  have ini : path 0=initial (z k) := (PZ k).initial false (z k)
  have tube := (loc (Z k) (PZ k) (z k) (gz k) false H h0).tube
  have initA : path 0 (J k,0) = -|P.1.1| := by simpa [ini,J,P] using signed_readout i (z k) (j k) true (marked k)
  have initAbs : |path 0 (J k,0)|=|P.1.1| := by rw [initA,abs_neg,abs_abs]
  have nonz : path 0 (J k,0)≠0 := by rw [initA];exact neg_ne_zero.mpr (abs_pos.mpr ha).ne'
  have len : length (path 0) (J k)=√(P.1.1^2+P.1.2^2+(physicalScale (w k)*P.2)^2) := by
    rw [ini];exact marked_length i (z k) (j k) _ (marked k)
  let c := multiplier (Z k) (z k) (j k) P.1.1
  have hp : 0<6*|P.1.1| := mul_pos (by norm_num) (abs_pos.mpr ha)
  have cb (t : ℝ) (mem : t∈Icc 0 H) : |c t+1/6| ≤ ξ k := by
    have bound := (readout_bound (path t-path 0) (J k)).trans (tube t mem (J k))
    change |path t (J k,0)-path 0 (J k,0)| ≤ _ at bound
    rw [len,initA,sub_neg_eq_add] at bound
    change |path t (J k,0)/(6*|P.1.1|)+1/6| ≤ _
    rw [show path t (J k,0)/(6*|P.1.1|)+1/6=(path t (J k,0)+|P.1.1|)/(6*|P.1.1|) by field_simp [show |P.1.1|≠0 from (abs_pos.mpr ha).ne'],
      abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right bound hp.le
  let r := fun t => residual (circleInput 3) y (widthScale (w k+w k)) (path t)
  have fl (t : ℝ) : leftSignal l (Z k) (z k) t=r t l := node_rms l _
  have fr (t : ℝ) : rightSignal i l (Z k) (z k) t=2*r t i-r t l := by
    simp only [rightSignal,Function.comp_apply,otherEval,sub_apply,smul_apply,smul_eq_mul,rgrid,gridR,node_rms];rfl
  have orien := off_orientation i (z k) (j k) _ (marked k) outside
  have diff0 : (0:Fin 3)≠i := by rcases pair with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have diffl : l≠i := by rcases pair with ⟨e,q⟩|⟨e,q⟩ <;> rw [e,q] <;> decide
  have sides := center_gates pair (rfl : l=CircleFiniteMesh.threeNeighbor i (decide (0<P.1.2)))
  have F := (PZ k).flow false (z k) H h0
  constructor
  · have orig := physical_resonant (show 0<widthScale (w k+w k) from by unfold widthScale; positivity) (SmoothBias.rate_pos false) h0 i l (J k) F nonz pair
      (by rw [uIcc_of_le h0]; exact tube)
      (fun n hn => ini ▸ (le_max_left ..).trans_lt (outside n hn))
      (by rw [(PZ k).initial];exact (orien 0 diff0).trans sides.1) (by rw [(PZ k).initial];exact (orien l diffl).trans sides.2)
    change Window (fun t => c t*leftSignal l (Z k) (z k) t) (fun t => -(c t*rightSignal i l (Z k) (z k) t)) _ 0 H 0
    simp only [fl,fr]
    simpa only [c,multiplier,initAbs,r,path,J,X,orbit,P] using orig
  · have ac := grid_ac F
    have cr : ContinuousOn (rgrid (Z k) (z k)) (Icc 0 H) := by
      change ContinuousOn (fun t => gridR y (Z k false (z k) t)) _
      rw [←uIcc_of_le h0];exact ac.continuousOn
    have cc : ContinuousOn c (Icc 0 H) := by
      apply ContinuousOn.div_const
      simpa only [uIcc_of_le h0] using (F.ac (J k,0)).continuousOn
    exact split_fields root.lt root.pmem root.qmem lo hi root.mono_f root.mono_g cc
      ((nodeEval l).continuous.comp_continuousOn cr) ((otherEval i l).continuous.comp_continuousOn cr)
      (fun t hm => by linarith only [(abs_le.mp (cb t hm)).2,small]) root.roots le ri small1 small2 close
      (fun t hm => ⟨abs_le.mpr ⟨by linarith only [(abs_le.mp (cb t hm)).1,small],by linarith only [(abs_le.mp (cb t hm)).2,small]⟩,cb t hm⟩)

end CircleFiniteWidth.ReLUSplitEvent
