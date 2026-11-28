module
public import ReLUPhysicalNode
public import ReLUNodeEvent
public import ReLUThreeFluctuation
import all ReLUPhysicalNode
import all ReLUFixedMark
import all ReLUObservedMesh
import Mathlib.Tactic

/-! The finite-time expected true grid-gate contribution, with precisely the
Gaussian-averaged two-sign coefficient of the released target-specific mesh. -/
@[expose] public section
noncomputable section
open Filter Real Set MeasureTheory CircleFiniteMesh
open scoped Topology
namespace CircleFiniteWidth.ReLUPhysicalNode
open ReLUExperiment ReLUFluxTransfer ReLUObservedTransfer ReLUFixedMark
open ReLUGaussianFlux ReLUHeadlinePrefix ReLUHeadlineMarks ReLUNodeEvent

theorem from_fluctuation {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed q : Bool)
    (i : Fin N) {T : ℝ} (ht : 0≤T)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (labels N mixed) (Z L))
    (g : (L : ℕ) → Gates N L) (mg : ∀ L,Measurable (g L).uncurry)
    (hg : ∀ L z,ReLUProjectedDrift.Represents (labels N mixed) (SmoothBias.rate q) (Z L q z) (g L z))
    (err : N=3 → mixed=true → ReLUPhysicalRoots.T<T → SmallError Z) :
    let A := fun (n : ℕ) (j : Fin (n+1)) (z : Sample (n+1)) => localized i (amplitude mixed) q T (g (n+1)) z j
    let f := mesh hn ho mixed (rate_cases q)
    Tendsto (fun n => ∫ z,|mass (A n) z-markedNode f i T| ∂law (n+1)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z,mass (A n) z ∂law (n+1)) atTop (𝓝 (markedNode f i T)) := by
  obtain ⟨H,mH,rH,tH,sH⟩ := uniform_score hn ho mixed ht Z P err
  apply from_common hn ho i mixed q ht _ Z P g mg hg H mH rH tH
  filter_upwards [sH q i g (fun L z => (mg L).comp measurable_prodMk_left) hg] with p hp
  intro η hη
  filter_upwards [hp η hη] with n h
  intro j z hz eq
  simpa only [difference,prefix_asFace,eq] using h j z hz eq

/-- Both targets and rates, including the slow three-node late-release cell,
for arbitrary measurable physical trajectories and compatible Borel gates. -/
theorem physical {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed q : Bool)
    (i : Fin N) {T : ℝ} (ht : 0≤T)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (labels N mixed) (Z L))
    (g : (L : ℕ) → Gates N L) (mg : ∀ L,Measurable (g L).uncurry)
    (hg : ∀ L z,ReLUProjectedDrift.Represents (labels N mixed) (SmoothBias.rate q) (Z L q z) (g L z)) :
    let A := fun (n : ℕ) (j : Fin (n+1)) (z : Sample (n+1)) => localized i (amplitude mixed) q T (g (n+1)) z j
    let f := mesh hn ho mixed (rate_cases q)
    Tendsto (fun n => ∫ z,|mass (A n) z-markedNode f i T| ∂law (n+1)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z,mass (A n) z ∂law (n+1)) atTop (𝓝 (markedNode f i T)) := by
  apply from_fluctuation hn ho mixed q i ht Z P g mg hg
  intro n m _
  subst N mixed
  apply ReLUThreeFluctuation.small_error Z
  intro L
  rw [←ReLUSplitEvent.target_eq]
  exact P L

end CircleFiniteWidth.ReLUPhysicalNode
