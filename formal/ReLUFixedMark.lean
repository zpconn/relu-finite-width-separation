module
public import ReLUFaceObservedPrimitive
public import ReLULabelMeasure
import all ReLUFaceObservedPrimitive
import all ReLUFaceObserved
import all ReLUFaceSampleWindows
import all ReLUFaceSamples
import all ReLUExperiment
import all ReLUPhysicalMarks
import all ReLUGaussianFlux
import all KappaPathTrace
import all KappaLargeGrid
import Mathlib.Tactic

/-! The sequential-to-uniform fixed-mark theorem for measured gate scores. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleFiniteMesh CircleKappaLargeGrid CircleReLUFaceStability
open CircleFiniteWidth.ReLUExperiment CircleFiniteWidth.ReLUFaceSamples CircleFiniteWidth.ReLUFaceTracking
open CircleFiniteWidth.ReLUFaceObserved CircleFiniteWidth.ReLUTargetModes CircleFiniteWidth.ReLUTubeMeasure
open CircleFiniteWidth.ReLUGaussianFlux CircleFiniteWidth.ReLUMirroredLocalization CircleFiniteWidth.ReLUFaceLabelLimit
open CircleFiniteWidth.ReLUUniformTracking
open scoped Topology
namespace CircleFiniteWidth.ReLUFixedMark

abbrev Face {N : ℕ} (β : ℝ) (q : Bool) (i : Fin N) (d : Bool) :=
  PathFamily N (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q)) (shape N β i) (center N β i d)
abbrev Gates (N L : ℕ) := Sample L → ℝ → Fin N → Fin (L+L) → ℝ
abbrev direction (p : Marks) := decide (0<p.1.2)
abbrev label (q : Bool) (p : Marks) := p.2/(SmoothBias.rate q*|p.1.1|)

/-- For an arbitrary width, particle, and seed sequence, local physical data produce
the canonical time-integrated gate score at every regular fixed mark. -/
theorem regular_sequence {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (i : Fin N) (β : ℝ) (q : Bool)
    (T : ℝ) (ht : 0 ≤ T) (w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (Z : (k : ℕ) → Trajectories (w k)) (P : ∀ k,Physical (target N β) (Z k))
    (z : (k : ℕ) → Sample (w k)) (good : ∀ k,z k∈typicalSet (target N β) (w k))
    (j : (k : ℕ) → Fin (w k)) {p : Marks} (marked : ∀ k,mark (angle N i) (z k) (j k)=p)
    (ha : p.1.1≠0) (hb : p.1.2≠0)
    (g : (k : ℕ) → ℝ → Fin N → Fin (w k+w k) → ℝ) (mg : ∀ k,Measurable (g k))
    (hg : ∀ k,ReLUProjectedDrift.Represents (target N β) (SmoothBias.rate q) (Z k q (z k)) (g k))
    (f : Face β q i (direction p)) (stable : PairTracks f T (label q p)) :
    Tendsto (fun k => score i β q T (g k) (z k) (j k)) atTop (𝓝 (prefixLabel f T (label q p))) := by
  let X := fun b k => ReLUFaceSampleWindows.orbit i q (Z k) (z k) (j k) p.1.1 b
  obtain ⟨E,he,nn,win⟩ := ReLUFaceSampleWindows.windows hn ho i β q T ht w hw Z P z good j marked ha hb
  obtain ⟨D,hd,pb⟩ := typical_bound hn ho i β q T ht w hw Z P z good j marked ha hb g mg hg
  apply prefix_of_moduli (Xp:=X false) (Xm:=X true) ht _ _ hd pb
  have init := fun k b => ReLUFaceSampleWindows.orbit_zero i q (P k) (z k) (j k) (marked k) b
  · exact (tracks_eventually stable.1 (win.mono (fun k h => by simpa only [ReLUFaceSampleWindows.side,Bool.false_eq_true,ite_false,ite_true,one_mul] using h false))
      nn he (by simp [X,init,f.xp0]) T ⟨ht,le_rfl⟩).abs
  · exact (tracks_eventually stable.2 (win.mono (fun k h => by simpa only [ReLUFaceSampleWindows.side,Bool.false_eq_true,ite_true,ite_false,neg_one_mul] using h true))
      nn he (by simp [X,ReLUFaceSampleWindows.orbit_zero i q (P _) _ _ (marked _),f.xm0]) T ⟨ht,le_rfl⟩).abs

/-- Current finite-width observable minus the canonical weighted Gaussian test. -/
def difference {N L : ℕ} (i : Fin N) (β : ℝ) (q : Bool) (T : ℝ) (f : ∀ d, Face β q i d)
    (g : Gates N L) (j : Fin L) (z : Sample L) :=
  weightedScore i β q T (g z) z j-markFlux (SmoothBias.rate q) (fun d => prefixLabel (f d) T) (mark (angle N i) z j)

theorem weight_difference {N L : ℕ} (i : Fin N) (β : ℝ) (q : Bool) (T : ℝ) (f : ∀ d,Face β q i d)
    (g : Gates N L) (j : Fin L) (z : Sample L) {p : Marks} (hm : mark (angle N i) z j=p) :
    difference i β q T f g j z=(SmoothBias.rate q*p.1.1^2/2)*(score i β q T (g z) z j-prefixLabel (f (direction p)) T (label q p)) := by
  have av : (z j).1=p.1.1 := by
    subst p
    simp only [mark,shrink,faceChart_coords]
  have chooseDir (F : Bool → ℝ → ℝ) (v : ℝ) : byTangent F p.1.2 v=F (direction p) v := by
    unfold byTangent direction
    split
    · rename_i h;rw [decide_eq_true h]
    · rename_i h;rw [decide_eq_false h]
  unfold difference weightedScore markFlux
  rw [hm,av,chooseDir,mul_sub]

/-- Any family of measured physical scores inherits the compact good-set uniform
estimate in all matched labels. The event may be narrowed arbitrarily. -/
theorem fixed_regular {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (i : Fin N) (β : ℝ) (q : Bool)
    {T : ℝ} (ht : 0 ≤ T) (f : ∀ d,Face β q i d)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (target N β) (Z L))
    (g : (L : ℕ) → Gates N L) (mg : ∀ L z,Measurable (g L z))
    (hg : ∀ L z,ReLUProjectedDrift.Represents (target N β) (SmoothBias.rate q) (Z L q z) (g L z))
    {p : Marks} (ha : p.1.1 ≠ 0) (hb : p.1.2 ≠ 0) (tr : PairTracks (f (direction p)) T (label q p)) :
    ∀ η : ℝ,0<η → ∀ᶠ n : ℕ in atTop, ∀ j z,z∈typicalSet (target N β) (n+1) →
      mark (angle N i) z j=p → |difference i β q T f (g (n+1)) j z| ≤ η := by
  apply fixed_mark_uniform
  intro a hA j z good marked
  let v := fun n => a n+1
  have hv : Tendsto v atTop atTop := (tendsto_add_atTop_nat 1).comp hA
  have H := regular_sequence hn ho i β q T ht v hv (fun n => Z (v n)) (fun n => P (v n)) z good j marked ha hb
    (fun n => g (v n) (z n)) (fun n => mg _ _) (fun n => hg _ _) (f (direction p)) tr
  have H' := (H.sub_const (prefixLabel (f (direction p)) T (label q p))).const_mul (SmoothBias.rate q*p.1.1^2/2)
  simp only [sub_self,mul_zero] at H'
  exact H'.congr (fun n => (weight_difference i β q T f (g (v n)) (j n) (z n) (marked n)).symm)

end CircleFiniteWidth.ReLUFixedMark
