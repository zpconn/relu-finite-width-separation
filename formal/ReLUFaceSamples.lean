module
public import ReLUAdaptiveMarks
public import ReLUFaceOrientation
public import ReLUFacePhysical
public import ReLUBulk
import all ReLUBulk
import all ReLUPhysicalMarks
import all ReLUTubeMeasure
import all ReLUExperiment
import all SmoothReadout
import all SmoothEnergy
import all CircleFlowPath
import all CircleTangentDrift
import all ReLUTubeProbability
import Mathlib.Tactic

/-! Geometry of the two physical particles belonging to a fixed Gaussian
mark. Conditioning on the mark leaves every other neuron unrestricted. -/
@[expose] public section
noncomputable section
open Filter Set Real CircleFlowPath CircleTangentDrift CircleFiniteMesh
open scoped Topology
namespace CircleFiniteWidth.ReLUFaceSamples
open ReLUTubeMeasure ReLUExperiment ReLUFaceOrientation

def particle {L : ℕ} (j : Fin L) (mirror : Bool) : Fin (L+L) :=
  if mirror then Fin.natAdd L j else Fin.castAdd L j

theorem particle_initial {L : ℕ} (z : Sample L) (j : Fin L) (mirror : Bool) :
    ReLUBulk.neuron (initial z) (particle j mirror) =
      (if mirror then -(z j).1 else (z j).1,(z j).2) := by
  let ω := (SmoothReadout.sampleEquiv L).symm z
  have he : (ω (j,0),ω (j,1),ω (j,2)) = z j :=
    congrFun ((SmoothReadout.sampleEquiv L).apply_symm_apply z) j
  rw [←he]
  have add : j.addNat L = Fin.natAdd L j := Fin.ext (Nat.add_comm _ _)
  cases mirror <;> simp [particle,ReLUBulk.neuron,initial,FrozenEndpointMoment.mirrorState,SmoothEnergy.mirror,ω]
  rw [add]; simp only [Fin.addCases_right,and_self]

theorem width_scale (L : ℕ) : CircleStrataDynamics.widthScale (L+L) = physicalScale L := by
  simp [CircleStrataDynamics.widthScale,physicalScale,Nat.cast_add,two_mul,one_div]

theorem mark_geometry {N L : ℕ} (i : Fin N) (z : Sample L) (j : Fin L) (b : Bool)
    {p : Marks} (h : mark (angle N i) z j = p) :
    let s := initial z
    let J := particle j b
    s (J,0) = (if b then -p.1.1 else p.1.1) ∧
    transverse s J i = p.1.2 ∧
    pre s J (circleInput N i) = physicalScale L * p.2 ∧
    length s J ^ 2 = p.1.1^2+p.1.2^2+(physicalScale L*p.2)^2 := by
  intro s J
  have hL : 0<L := (Nat.zero_le j.val).trans_lt j.isLt
  have e : physicalScale L≠0 := by unfold physicalScale; positivity
  have init := particle_initial z j b
  have a := congrArg (fun x : MirrorParity.Param => x.1) init
  have wx := congrArg (fun x : MirrorParity.Param => x.2.1) init
  have wy := congrArg (fun x : MirrorParity.Param => x.2.2) init
  change s (J,0) = _ at a
  change s (J,1) = (z j).2.1 at wx
  change s (J,2) = (z j).2.2 at wy
  subst p
  simp only [mark,faceChart_coords,shrink]
  simp only [show ∀ t : ℝ, physicalScale L*(t/physicalScale L)=t from fun t => by field_simp]
  refine ⟨a,?_,?_,?_⟩
  · change -sin _*s (J,1)+cos _*s (J,2)=_
    rw [wx,wy]
  · change cos (angle N i)*s (J,1)+sin (angle N i)*s (J,2)=_
    rw [wx,wy]
  · rw [length_sq,a,wx,wy]
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,neg_sq]
    all_goals linear_combination -((z j).2.1^2+(z j).2.2^2)*(sin_sq_add_cos_sq (angle N i))

theorem initial_normal {N L : ℕ} (i : Fin N) {Z : Trajectories L} {y : Fin N → ℝ}
    (P : Physical y Z) (q b : Bool) (z : Sample L) (j : Fin L) {p : Marks}
    (h : mark (angle N i) z j=p) :
    CircleReLUFaceStability.normalCoord (CircleStrataDynamics.widthScale (L+L)) (SmoothBias.rate q)
      (Z q z) (particle j b) (circleInput N i) 0 = p.2/(SmoothBias.rate q*|p.1.1|) := by
  obtain ⟨a,_,n,_⟩ := mark_geometry i z j b h
  have e : physicalScale L≠0 := by
    have : 0<L := (Nat.zero_le j.val).trans_lt j.isLt
    unfold physicalScale; positivity
  rw [CircleReLUFaceStability.normalCoord,P.initial,width_scale,a,n]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,abs_neg] <;> rw [mul_assoc,mul_div_mul_left _ _ e]

theorem sin_ne {N : ℕ} (odd : Odd N) (i l : Fin N) (hi : l≠i) :
    sin (angle N l-angle N i) ≠ 0 := by
  have h := ReLUTubeProbability.grid_det_ne odd (Ne.symm hi)
  change cos (angle N i)*sin (angle N l)-cos (angle N l)*sin (angle N i) ≠ 0 at h
  rwa [sin_sub,mul_comm (sin _) (cos _)]

/-- On any sequence of seeds with the same rescaled mark and nonzero tangent,
both true mirrored particles eventually lie outside all other training tubes.
The bound also includes their own initial normal, so it controls the gate orientation. -/
theorem other_nodes {N : ℕ} (odd : Odd N) (i : Fin N) (w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (z : (k : ℕ) → Sample (w k)) (j : (k : ℕ) → Fin (w k)) {p : Marks}
    (marked : ∀ k, mark (angle N i) (z k) (j k)=p) (ht : p.1.2≠0)
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0)) (b : Bool) :
    ∀ᶠ k : ℕ in atTop, ∀ l : Fin N, l≠i →
      let s := initial (z k)
      let J := particle (j k) b
      max (ρ k*length s J) |pre s J (circleInput N i)| < |pre s J (circleInput N l)| := by
  have es := scale_limits.2.1.comp hw
  let len := fun k => length (initial (z k)) (particle (j k) b)
  let n := fun k => pre (initial (z k)) (particle (j k) b) (circleInput N i)
  have geo := fun k => mark_geometry i (z k) (j k) b (marked k)
  have n0 : Tendsto n atTop (𝓝 0) :=
    (show Tendsto (fun k => physicalScale (w k)*p.2) atTop (𝓝 0) by simpa using es.mul_const p.2).congr
      (fun k => (geo k).2.2.1.symm)
  have l2 : Tendsto (fun k => len k^2) atTop (𝓝 (p.1.1^2+p.1.2^2)) := by
    have hh := tendsto_const_nhds (x:=p.1.1^2+p.1.2^2) |>.add (n0.pow 2)
    simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] using hh.congr
      (fun k => by rw [(geo k).2.2.2]; rw [show n k=_ from (geo k).2.2.1])
  have ltend : Tendsto len atTop (𝓝 (√(p.1.1^2+p.1.2^2))) := by
    exact l2.sqrt.congr (fun k => sqrt_sq (show 0≤len k from sqrt_nonneg _))
  have small : Tendsto (fun k => max (ρ k * len k) |n k|) atTop (𝓝 0) := by simpa using (hρ.mul ltend).max n0.abs
  apply eventually_all.mpr
  intro l
  by_cases eq : l=i
  · exact Eventually.of_forall (fun _ ne => (ne eq).elim)
  have h := ((n0.mul_const (cos (angle N l-angle N i))).add_const (p.1.2*sin (angle N l-angle N i))).abs
  have pos := abs_pos.mpr (mul_ne_zero ht (sin_ne odd i l eq))
  have hh : Tendsto (fun k => |pre (initial (z k)) (particle (j k) b) (circleInput N l)|)
      atTop (𝓝 |p.1.2*sin (angle N l-angle N i)|) := by
    simp only [zero_mul,zero_add] at h
    apply h.congr
    intro k
    rw [split_projection _ _ i l,(geo k).2.1]
  exact (small.eventually_lt hh pos).mono (fun k hk _ => hk)

/-- Choose the positive or negative readout in the same mirrored pair. -/
def mirrorBySign (a : ℝ) (negative : Bool) : Bool :=
  if 0<a then negative else !negative

def particleBySign {L : ℕ} (j : Fin L) (a : ℝ) (negative : Bool) :=
  particle j (mirrorBySign a negative)

theorem signed_readout {N L : ℕ} (i : Fin N) (z : Sample L) (j : Fin L) (b : Bool)
    {p : Marks} (hm : mark (angle N i) z j=p) :
    initial z (particleBySign j p.1.1 b,0) = (if b then -1 else 1)*|p.1.1| := by
  rw [particleBySign,(mark_geometry i z j (mirrorBySign p.1.1 b) hm).1]
  by_cases hp : 0<p.1.1
  · cases b <;> simp [mirrorBySign,hp,abs_of_pos hp]
  · cases b <;> simp [mirrorBySign,hp,abs_of_nonpos (le_of_not_gt hp)]

theorem signed_abs {N L : ℕ} (i : Fin N) (z : Sample L) (j : Fin L) (b : Bool)
    {p : Marks} (hm : mark (angle N i) z j=p) :
    |initial z (particleBySign j p.1.1 b,0)|=|p.1.1| := by
  rw [signed_readout i z j b hm]
  cases b <;> simp

theorem marked_length {N L : ℕ} (i : Fin N) (z : Sample L) (j : Fin L) (b : Bool)
    {p : Marks} (hm : mark (angle N i) z j=p) :
    length (initial z) (particle j b) = √(p.1.1^2+p.1.2^2+(physicalScale L*p.2)^2) := by
  rw [←(mark_geometry i z j b hm).2.2.2,sqrt_sq (show 0≤length (initial z) (particle j b) from sqrt_nonneg _)]

theorem marked_length_limit (w : ℕ→ℕ) (hw : Tendsto w atTop atTop) (p : Marks) :
    Tendsto (fun k => √(p.1.1^2+p.1.2^2+(physicalScale (w k)*p.2)^2)) atTop
      (𝓝 (√(p.1.1^2+p.1.2^2))) := by
  have e := scale_limits.2.1.comp hw
  simpa only [Function.comp_apply,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
    using ((tendsto_const_nhds (x:=p.1.1^2+p.1.2^2)).add ((e.mul_const p.2).pow 2)).sqrt

theorem off_orientation {N L : ℕ} (i : Fin N) (z : Sample L) (j : Fin L) (b : Bool)
    {p : Marks} (hm : mark (angle N i) z j=p) {ρ : ℝ}
    (off : ∀ l : Fin N,l≠i →
      let s := initial z
      let J := particle j b
      max (ρ*length s J) |pre s J (circleInput N i)| < |pre s J (circleInput N l)|) :
    ∀ l : Fin N,l≠i → actualGate (pre (initial z) (particle j b) (circleInput N l)) =
      tangentGate i (decide (0<p.1.2)) l := by
  have ori := actual_orientation (initial z) (particle j b) i _ le_rfl
    (fun l hl => (le_max_right _ _).trans_lt (off l hl))
  simpa only [(mark_geometry i z j b hm).2.1] using ori

end CircleFiniteWidth.ReLUFaceSamples
