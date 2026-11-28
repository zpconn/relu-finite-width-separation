module
public import ReLUAllFixedMarks
public import ReLUObservedMesh
import all ReLUSplitEvent
import all ReLUPhysicalRoots
import all ReLUGaussianFlux
import all ReLUHeadlinePrefix
import all ReLUFixedMark
import Mathlib.Tactic

/-! A single seed event suffices for all measured node scores at the given
horizon. Only the mixed three-node post-release case uses probabilistic
control of the physical pre-release residual fluctuation. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleFiniteMesh
open scoped Topology
namespace CircleFiniteWidth.ReLUNodeEvent
open ReLUExperiment ReLUUniformTracking ReLUFixedMark ReLUHeadlinePrefix
open ReLUTubeMeasure ReLUGaussianFlux ReLUPhysicalRoots ReLUObservedTransfer

def SmallError (Z : (L : ℕ) → Trajectories L) : Prop :=
  ∀ ε : ℝ,0<ε → Tendsto (fun L => (law L).real {z | ε < |fluctuationError (Z L) z|}) atTop (𝓝 0)

/-- A common localized event across both physical rates, both tangent
orientations, and every grid node. -/
theorem exists_common {N : ℕ} [NeZero N] (mixed : Bool) (H : ℝ)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (labels N mixed) (Z L))
    (err : N=3 → mixed=true → T<H → SmallError Z) :
    ∃ δ>0,∃ G : (L : ℕ) → Set (Sample L), (∀ L,0<L → MeasurableSet (G L)) ∧
      Tendsto (fun L => (law L).real (G L)ᶜ) atTop (𝓝 0) ∧
      (∀ L,G L ⊆ typicalSet (labels N mixed) L) ∧
      (N=3 → mixed=true → T<H → ∀ L z,z∈G L → ∀ i l,
        ReLUResonanceRelease.Resonant i l → z∉rootEvent δ i l (Z L)) := by
  by_cases special : N=3 ∧ mixed=true ∧ T<H
  · obtain ⟨rfl,rfl,late⟩ := special
    have hP (L : ℕ) : Physical ReLUPreRelease.target (Z L) := by rw [←ReLUSplitEvent.target_eq];exact P L
    obtain ⟨δ,hd,G,meas,rare,valid⟩ := ReLUSplitEvent.joint_event Z hP (err rfl rfl late)
    exact ⟨δ,hd,G,fun L _ => meas L,rare,fun L z hz => (valid L z hz).1,
      fun _ _ _ L z hz => (valid L z hz).2⟩
  · refine ⟨1,one_pos,typicalSet (labels N mixed),fun L => typicalSet_measurable _,
      ReLUSplitEvent.typical_failure_zero _,fun _ => Subset.rfl,?_⟩
    exact fun n m h => (special ⟨n,m,h⟩).elim

/-- On the common event the actual gate score converges uniformly over
every particle and seed with the given mark, for almost every fixed mark. -/
theorem uniform_score {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (mixed : Bool)
    {H : ℝ} (hH : 0 ≤ H) (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (labels N mixed) (Z L))
    (err : N=3 → mixed=true → T<H → SmallError Z) :
    ∃ G : (L : ℕ) → Set (Sample L), (∀ L,0<L → MeasurableSet (G L)) ∧
      Tendsto (fun L => (law L).real (G L)ᶜ) atTop (𝓝 0) ∧
      (∀ L,G L ⊆ typicalSet (labels N mixed) L) ∧
      ∀ (q : Bool) (i : Fin N) (g : (L : ℕ) → Gates N L), (∀ L z,Measurable (g L z)) →
      (∀ L z,ReLUProjectedDrift.Represents (labels N mixed) (SmoothBias.rate q) (Z L q z) (g L z)) →
      ∀ᵐ p ∂limitingMarks,∀ η : ℝ,0<η → ∀ᶠ n : ℕ in atTop,
        ∀ j z,z∈G (n+1) → mark (angle N i) z j=p →
          |ReLUFaceObserved.weightedScore i (amplitude mixed) q H (g (n+1) z) z j -
            markFlux (SmoothBias.rate q) (fun d => prefixLabel (mesh hn ho mixed (rate_cases q) i d) H) p| ≤ η := by
  obtain ⟨δ,hd,G,meas,rare,typ,sep⟩ := exists_common mixed H Z P err
  refine ⟨G,meas,rare,typ,?_⟩
  intro q i g mg hg
  let f := mesh hn ho mixed (rate_cases q)
  have sel : SelectedAt i mixed q (asFace f i) := fun d => immediateSelected hn ho mixed q (rate_cases q) i d
  have stable := uniform_physical hn ho i mixed q hH hd (asFace f i) sel Z P g mg hg G typ (fun n m _ => sep n m)
  filter_upwards [stable] with p hp
  intro η hη
  filter_upwards [hp η hη] with n he
  intro j z hz hm
  simpa only [difference,hm,prefix_asFace,f] using he j z hz hm

end CircleFiniteWidth.ReLUNodeEvent
