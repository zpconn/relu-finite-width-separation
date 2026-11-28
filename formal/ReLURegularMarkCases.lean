module
public import ReLUFixedMark
public import ReLUHeadlinePrefix
import all ReLUMixedCanonical
import all NGridIdentification
import all ReLUResonance
import all KappaPathTrace
import all FiniteKappaMesh
import Mathlib.Tactic

/-! Classify each physical face at a finite observation horizon. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleFiniteMesh CircleKappaLargeGrid
open CircleFiniteWidth.ReLUExperiment CircleFiniteWidth.ReLUFaceTracking
open CircleFiniteWidth.ReLUFaceObserved CircleFiniteWidth.ReLUTargetModes CircleFiniteWidth.ReLUTubeMeasure
open CircleFiniteWidth.ReLUGaussianFlux CircleFiniteWidth.ReLUUniformTracking CircleFiniteWidth.ReLUHeadlinePrefix
open scoped Topology
namespace CircleFiniteWidth.ReLUFixedMark

def IsLate {N : ℕ} (i : Fin N) (d : Bool) (mixed q : Bool) (H : ℝ) :=
  N=3 ∧ mixed=true ∧ q=false ∧ speed N i d=0 ∧ ReLUResonance.zeroTime (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q))<H

theorem rate_cases (q : Bool) : SmoothBias.rate q=1/2 ∨ SmoothBias.rate q=2 := by cases q <;> simp [SmoothBias.rate]

theorem regular_marks {N : ℕ} (hn : 3 ≤ N) (ho : Odd N) (i : Fin N) (d mixed q : Bool) {T : ℝ}
    (ht : 0 ≤ T) (early : ¬IsLate i d mixed q T) (f : Face (amplitude mixed) q i d) :
    ∀ᵐ z : ℝ,PairTracks f T z := by
  cases mixed with
  | false =>
    have go {c C : ℝ} (hc : c=0) (hC : C=0) (F : PathFamily N (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q)) c C) :
        ∀ᵐ z : ℝ,PairTracks F T z := by
      subst c C;exact constant_tracking (by exact_mod_cast (show 0<N by omega)) F
    exact go (by simp [shape,amplitude]) (by simp [ReLUFaceObserved.center,amplitude]) f
  | true =>
    have go {c C : ℝ} (hc : c=cos (angle N i)) (hC : C=speed N i d)
        (F : PathFamily N (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q)) c C) :
        ∀ᵐ z : ℝ,PairTracks F T z := by
      subst c C
      by_cases five : 5 ≤ N
      · exact mixed_five_up five ho i d _ ht F
      have three : N=3 := by obtain ⟨k,hk⟩ := ho;omega
      subst N
      by_cases reg : speed 3 i d ≠ 0 ∨ SmoothBias.rate q=2
      · exact three_regular_tracking i d (rate_cases q) reg ht F
      push Not at reg
      have zero := reg.1
      have slow : q=false := by cases q <;> simp_all [SmoothBias.rate]
      subst q
      have pre : T ≤ ReLUResonance.zeroTime (rate0 3 (SmoothBias.rate false)) (rate1 3 (SmoothBias.rate false)) :=
        le_of_not_gt fun hh => early ⟨rfl,rfl,rfl,zero,hh⟩
      have order : rate1 3 (SmoothBias.rate false)<rate0 3 (SmoothBias.rate false) := by
        rw [(n3_rates _).1,(n3_rates _).2];exact ReLUResonance.rate_orders.1
      have middle {C c : ℝ} (hc : c= -1/2) (hC : C=0)
          (v : PathFamily 3 (rate0 3 (SmoothBias.rate false)) (rate1 3 (SmoothBias.rate false)) c C) :
          ∀ᵐ z : ℝ,PairTracks v T z := by subst c C;exact center_pretracking order pre v
      exact middle (ReLUMixedCanonical.center zero) zero F
    exact go (by simp [shape,amplitude]) (by simp [ReLUFaceObserved.center,amplitude]) f

theorem uniform_regular_marks {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (i : Fin N) (mixed q : Bool)
    {T : ℝ} (ht : 0 ≤ T) (f : ∀ d, Face (amplitude mixed) q i d)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (labels N mixed) (Z L))
    (g : (L : ℕ) → Gates N L) (mg : ∀ L z,Measurable (g L z))
    (hg : ∀ L z,ReLUProjectedDrift.Represents (labels N mixed) (SmoothBias.rate q) (Z L q z) (g L z)) :
    ∀ᵐ p ∂limitingMarks, ¬IsLate i (direction p) mixed q T → ∀ η : ℝ,0<η → ∀ᶠ n : ℕ in atTop,
      ∀ j z,z∈typicalSet (labels N mixed) (n+1) → mark (angle N i) z j=p →
        |difference i (amplitude mixed) q T f (g (n+1)) j z| ≤ η := by
  have aelike (d : Bool) : ∀ᵐ u : ℝ, ¬IsLate i d mixed q T → PairTracks (f d) T u := by
    by_cases late : IsLate i d mixed q T
    · exact ae_of_all _ fun _ n => (n late).elim
    · exact (regular_marks hn ho i d mixed q ht late (f d)).mono fun _ h _ => h
  have hz := ReLULabelMeasure.ae_label (SmoothBias.rate_pos q) aelike
  filter_upwards [hz] with p hp
  intro regular
  exact fixed_regular hn ho i (amplitude mixed) q ht f Z P g mg hg hp.1 hp.2.1 (hp.2.2 regular)

end CircleFiniteWidth.ReLUFixedMark
