module
public import ReLURegularMarkCases
public import ReLUMarkedSplit
import all ReLUMixedCanonical
import all ReLUMarkedSplit
import all NGridIdentification
import all ReLUFixedMark
import all ReLUHeadlinePrefix
import all ReLUGaussianFlux
import all KappaLargeGrid
import all KappaPathTrace
import Mathlib.Tactic

/-! Convert the physical three-node displaced residual roots, with their common
readout multiplier and the chosen signed trajectories, into the fixed-mark
estimate for the measured score through resonance. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleFiniteMesh CircleKappaLargeGrid CircleReLUFaceStability
open CircleFiniteWidth.ReLUExperiment CircleFiniteWidth.ReLUFaceObserved CircleFiniteWidth.ReLUTargetModes
open CircleFiniteWidth.ReLUTubeMeasure CircleFiniteWidth.ReLUGaussianFlux CircleFiniteWidth.ReLUUniformTracking
open CircleFiniteWidth.ReLUFaceLabelLimit CircleFiniteWidth.ReLUSymmetricRelease CircleFiniteWidth.ReLUPhysicalRoots
open scoped Topology
namespace CircleFiniteWidth.ReLUFixedMark

private theorem select_roots {P : ℕ → ℝ → ℝ → Prop} {s : ℝ} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (ex : ∀ᶠ n in atTop,∃ p q, |p-s| ≤ u n ∧ |q-s| ≤ u n ∧ P n p q) :
    ∃ p q : ℕ → ℝ,Tendsto p atTop (𝓝 s) ∧ Tendsto q atTop (𝓝 s) ∧ ∀ᶠ n in atTop,P n (p n) (q n) := by
  classical
  let W := fun n p q => |p-s| ≤ u n ∧ |q-s| ≤ u n ∧ P n p q
  have box (n) : ∃ p q,(∃ x y,W n x y) → W n p q := by
    by_cases h : ∃ x y,W n x y
    · obtain ⟨p,q,hh⟩ := h;exact ⟨p,q,fun _ => hh⟩
    · exact ⟨s,s,fun bb => (h bb).elim⟩
  choose p q hpq using box
  have yes := ex.mono (fun n h => hpq n h)
  refine ⟨p,q,?_,?_,yes.mono (fun n h => h.2.2)⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) (yes.mono fun n h => h.1) hu
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) (yes.mono fun n h => h.2.1) hu

private theorem widen {l r X : ℝ → ℝ} {p q E D : ℝ} (x : Window l r X p q E) (h : E ≤ D) :
    Window l r X p q D := ⟨x.ac,x.ode.mono fun _ ⟨g,v,hg,hv,he⟩ => ⟨g,v,hg,hv,he.trans h⟩⟩

/-- The limiting terminal mark as a predicate in the initial label, so that the
null exceptional set can be scaled and then pulled back through the Gaussian mark. -/
private def RRule {c C A B : ℝ} (f : PathFamily 3 A B c C) (H z : ℝ) : Prop :=
  ∀ {Xp Xm l r : ℕ → ℝ → ℝ} {p q E D F : ℕ → ℝ} {V : ℝ},
    (∀ᶠ n in atTop,Window (leftV 3 A B c C) (rightV 3 A B c C) (Xp n) 0 H (E n)) →
    (∀ᶠ n in atTop,Window (fun t => -leftV 3 A B c C t) (fun t => -rightV 3 A B c C t) (Xm n) 0 H (E n)) →
    (∀ᶠ n in atTop,Window (l n) (r n) (Xm n) 0 H 0 ∧ SplitFields (ReLUImmediate.w a b) (l n) (r n) (p n) (q n) H V (D n)) →
    Tendsto p atTop (𝓝 T) → Tendsto q atTop (𝓝 T) →
    (∀ n,Xp n 0=z) → (∀ n,Xm n 0=z) → (∀ n,0 ≤ E n) → Tendsto E atTop (𝓝 0) → Tendsto D atTop (𝓝 0) →
    (∀ᶠ n in atTop, |F n-orbit 3 A B c C H z (|Xp n H|) (|Xm n H|)| ≤ E n*H) →
    Tendsto F atTop (𝓝 (prefixLabel f H z))

private theorem rule {i : Fin 3} {d : Bool} (zero : speed 3 i d=0) {H : ℝ} (hH : T < H)
    (f : Face 1 false i d) (im : ∀ t,T<t → ∀ z,f.xm z t≠0) : ∀ᵐ z : ℝ,RRule f H z := by
  have gen {A B c C : ℝ} (ha : A=a) (hb : B=b) (hc : c= -1/2) (hC : C=0) (F : PathFamily 3 A B c C)
      (imm : ∀ t,T<t → ∀ z,F.xm z t≠0) : ∀ᵐ z : ℝ,RRule F H z := by
    subst A B c C
    exact resonant_prefix ReLUResonance.rate_orders.1 hH.le F imm
  exact gen (n3_rates _).1 (n3_rates _).2 (by simp only [shape,one_mul];exact ReLUMixedCanonical.center zero)
    (by simp only [ReLUFaceObserved.center,one_mul,zero]) f im

private theorem resonant_sequence (i : Fin 3) {H δ : ℝ} (hH : T<H) (hδ : 0<δ)
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (Z : (k : ℕ) → Trajectories (w k))
    (P : ∀ k,Physical (target 3 1) (Z k)) (z : (k : ℕ) → Sample (w k))
    (good : ∀ k,z k∈typicalSet (target 3 1) (w k)) (j : (k : ℕ) → Fin (w k)) {p : Marks}
    (marked : ∀ k,mark (angle 3 i) (z k) (j k)=p) (ha : p.1.1≠0) (hb : p.1.2≠0)
    (zero : speed 3 i (direction p)=0) (sep : ∀ k,z k∉rootEvent δ i (threeNeighbor i (direction p)) (Z k))
    (g : (k : ℕ) → ℝ → Fin 3 → Fin (w k+w k) → ℝ) (mg : ∀ k,Measurable (g k))
    (hg : ∀ k,ReLUProjectedDrift.Represents (target 3 1) (SmoothBias.rate false) (Z k false (z k)) (g k))
    (f : Face 1 false i (direction p)) (atMark : RRule f H (label false p)) :
    Tendsto (fun k => score i 1 false H (g k) (z k) (j k)) atTop (𝓝 (prefixLabel f H (label false p))) := by
  let X := fun b k => ReLUFaceSampleWindows.orbit i false (Z k) (z k) (j k) p.1.1 b
  have ht := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le.trans hH.le
  obtain ⟨E,he,nn,win⟩ := ReLUFaceSampleWindows.windows (by decide : 3 ≤ 3) (by decide) i 1 false H ht w hw Z P z good j marked ha hb
  obtain ⟨A,hA,prim⟩ := typical_bound (by decide : 3 ≤ 3) (by decide) i 1 false H ht w hw Z P z good j marked ha hb g mg hg
  obtain ⟨u,D,hu,hD,event⟩ := ReLUSplitEvent.marked_split hH hδ w hw Z P z good j marked ha hb zero sep
  obtain ⟨t₁,t₂,h₁,h₂,fields⟩ := select_roots hu event
  let K := fun n => max (E n) (A n)
  have hK : Tendsto K atTop (𝓝 0) := by simpa [K] using he.max hA
  refine atMark (Xp:=X false) (Xm:=X true) (E:=K) ?_ ?_ fields h₁ h₂
    (fun n => ReLUFaceSampleWindows.orbit_zero i false (P n) _ _ (marked n) false)
    (fun n => ReLUFaceSampleWindows.orbit_zero i false (P n) _ _ (marked n) true)
    (fun n => (nn n).trans (le_max_left _ _)) hK hD ?_
  · filter_upwards [win] with n hh
    apply widen (E:=E n) _ (le_max_left _ _)
    simpa only [X,Nat.cast_ofNat,ReLUFaceSampleWindows.side,Bool.false_eq_true,ite_true,ite_false,one_mul,shape,ReLUFaceObserved.center,direction] using hh false
  · filter_upwards [win] with n hh
    apply widen (E:=E n) _ (le_max_left _ _)
    simpa only [X,Nat.cast_ofNat,ReLUFaceSampleWindows.side,Bool.false_eq_true,ite_true,ite_false,neg_one_mul,one_mul,shape,ReLUFaceObserved.center,direction] using hh true
  · exact prim.mono (fun n hh => hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht))

theorem uniform_slow_center (i : Fin 3) {H δ : ℝ} (hH : T<H) (hδ : 0<δ)
    (f : ∀ d, Face 1 false i d) (im : ∀ d,speed 3 i d=0 → ∀ t,T<t → ∀ z,(f d).xm z t≠0)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (target 3 1) (Z L))
    (g : (L : ℕ) → Gates 3 L) (mg : ∀ L z,Measurable (g L z))
    (hg : ∀ L z,ReLUProjectedDrift.Represents (target 3 1) (SmoothBias.rate false) (Z L false z) (g L z)) :
    ∀ᵐ p ∂limitingMarks,speed 3 i (direction p)=0 → ∀ η : ℝ,0<η → ∀ᶠ n : ℕ in atTop,
      ∀ j z,z∈typicalSet (target 3 1) (n+1) ∩ (rootEvent δ i (threeNeighbor i (direction p)) (Z (n+1)))ᶜ →
        mark (angle 3 i) z j=p → |difference i 1 false H f (g (n+1)) j z| ≤ η := by
  have aelike (d : Bool) : ∀ᵐ u : ℝ,speed 3 i d=0 → RRule (f d) H u := by
    by_cases zero : speed 3 i d=0
    · exact (rule zero hH (f d) (im d zero)).mono fun z hz _ => hz
    · exact ae_of_all _ fun _ h => (zero h).elim
  filter_upwards [ReLULabelMeasure.ae_label (SmoothBias.rate_pos false) aelike] with p hp
  intro zero
  apply fixed_mark_uniform
  intro a hA j z good marked
  let v := fun k => a k+1
  have hv : Tendsto v atTop atTop := (tendsto_add_atTop_nat 1).comp hA
  have obs := resonant_sequence i hH hδ v hv (fun k => Z (v k)) (fun k => P (v k)) z (fun k => (good k).1) j
    marked hp.1 hp.2.1 zero (fun k => (good k).2) (fun k => g (v k) (z k)) (fun k => mg _ _) (fun k => hg _ _)
    (f (direction p)) (hp.2.2 zero)
  have H' := (obs.sub_const (prefixLabel (f (direction p)) H (label false p))).const_mul (SmoothBias.rate false*p.1.1^2/2)
  simp only [sub_self,mul_zero] at H'
  exact H'.congr (fun k => (weight_difference i 1 false H f (g (v k)) (j k) (z k) (marked k)).symm)

end CircleFiniteWidth.ReLUFixedMark
