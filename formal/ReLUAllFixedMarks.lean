module
public import ReLUResonantFixedMark
import all ReLUMixedCanonical
import all ReLUHeadlinePrefix
import all ReLUPhysicalRoots
import all ReLUMarkedSplit
import all ReLUFixedMark
import all NGridIdentification
import all FiniteKappaMesh
import Mathlib.Tactic

/-! A uniform fixed-mark estimate for both physical rates, targets, and every
odd grid. Its special three-node event is required only beyond the actual root. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleFiniteMesh CircleKappaLargeGrid
open CircleFiniteWidth.ReLUExperiment CircleFiniteWidth.ReLUFaceObserved CircleFiniteWidth.ReLUTargetModes
open CircleFiniteWidth.ReLUTubeMeasure CircleFiniteWidth.ReLUGaussianFlux CircleFiniteWidth.ReLUUniformTracking
open CircleFiniteWidth.ReLUPhysicalRoots CircleFiniteWidth.ReLUHeadlinePrefix
open scoped Topology
namespace CircleFiniteWidth.ReLUFixedMark

/-- The coherent choice condition for one oriented pair of paths at every time after
the symmetric release. The other faces and both constant-target copies impose no
additional gate choice. -/
def SelectedAt {N : ℕ} (i : Fin N) (mixed q : Bool) (f : ∀ d, Face (amplitude mixed) q i d) : Prop :=
  ∀ d,N=3 → mixed=true → q=false → speed N i d=0 → ∀ t,
    ReLUResonance.zeroTime (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q))<t →
    ∀ z,(f d).xm z t≠0

theorem uniform_physical {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (i : Fin N) (mixed q : Bool)
    {H δ : ℝ} (hH : 0 ≤ H) (hδ : 0<δ) (f : ∀ d, Face (amplitude mixed) q i d) (selected : SelectedAt i mixed q f)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (labels N mixed) (Z L))
    (g : (L : ℕ) → Gates N L) (mg : ∀ L z,Measurable (g L z))
    (hg : ∀ L z,ReLUProjectedDrift.Represents (labels N mixed) (SmoothBias.rate q) (Z L q z) (g L z))
    (G : (L : ℕ) → Set (Sample L)) (typ : ∀ L,G L ⊆ typicalSet (labels N mixed) L)
    (separated : N=3 → mixed=true → q=false → T<H → ∀ L z,z∈G L → ∀ u v,
      ReLUResonanceRelease.Resonant u v → z∉rootEvent δ u v (Z L)) :
    ∀ᵐ p ∂limitingMarks,∀ η : ℝ,0<η → ∀ᶠ n : ℕ in atTop,
      ∀ j z,z∈G (n+1) → mark (angle N i) z j=p →
        |difference i (amplitude mixed) q H f (g (n+1)) j z| ≤ η := by
  have early := uniform_regular_marks hn ho i mixed q hH f Z P g mg hg
  have rt : ReLUResonance.zeroTime (rate0 3 (SmoothBias.rate false)) (rate1 3 (SmoothBias.rate false))=T := by
    rw [(n3_rates _).1,(n3_rates _).2];rfl
  by_cases special : N=3 ∧ mixed=true ∧ q=false ∧ T<H
  · obtain ⟨rfl,rfl,rfl,after⟩ := special
    have im (d : Bool) (h : speed 3 i d=0) (t) (ht : T<t) (z) : (f d).xm z t≠0 :=
      selected d rfl rfl rfl h t (rt ▸ ht) z
    have late := uniform_slow_center i after hδ f im Z P g mg hg
    filter_upwards [late,early] with p l e
    intro η hh
    by_cases zero : speed 3 i (direction p)=0
    · filter_upwards [l zero η hh] with n hn
      intro j z hz hm
      exact hn j z ⟨typ _ hz,separated rfl rfl rfl after _ _ hz i _ (ReLUSplitEvent.center_neighbor zero)⟩ hm
    · filter_upwards [e (fun nn => zero nn.2.2.2.1) η hh] with n hn
      exact fun j z hz hm => hn j z (typ _ hz) hm
  · filter_upwards [early] with p e
    have nonlate : ¬IsLate i (direction p) mixed q H := by
      rintro ⟨rfl,rfl,rfl,_,hh⟩
      exact special ⟨rfl,rfl,rfl,rt ▸ hh⟩
    intro η hh
    filter_upwards [e nonlate η hh] with n h
    exact fun j z hz hm => h j z (typ _ hz) hm

end CircleFiniteWidth.ReLUFixedMark
