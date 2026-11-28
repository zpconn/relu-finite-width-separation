module
public import ReLUOneRatePrefix
public import ReLUNodeLimit
public import ReLUPreReleaseStrip
public import HeadlineReLU
import all ReLUOneRatePrefix
import all ReLUNodeLimit
import all ReLURegularMarkCases
import Mathlib.Tactic

/-! One-rate physical prefix, including its measured expectation and sign, for both target labels. -/
@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace CircleFiniteWidth.ReLUPhysicalRate
open ReLUExperiment ReLUHeadlinePrefix ReLUProjectedDrift ReLUFixedMark

/-- Only the resonant three-node late release requires a fluctuation estimate. -/
theorem from_fluctuation {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed q : Bool)
    {T : ℝ} (ht : 0≤T) (Z : (L : ℕ) → Trajectories L) (P : ∀ L, Physical (labels N mixed) (Z L))
    (g : (L : ℕ) → GateFamily N L) (mg : ∀ L, Measurable (Function.uncurry (g L q)))
    (rep : ∀ L z, Represents (labels N mixed) (SmoothBias.rate q) (Z L q z) (g L q z))
    (err : N=3 → mixed=true → ReLUPhysicalRoots.T<T → ReLUNodeEvent.SmallError Z) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*ReLUPhysicalPrefix.single (labels N mixed) (Z L) (g L) q T)
      atTop (𝓝 (-singlePrefix (mesh hn ho mixed (rate_cases q)) T/(N:ℝ)^2)) :=
  ReLUOneRatePrefix.limit_of_node_means hn ho mixed q T ht Z P g mg rep _
    (fun i => (ReLUPhysicalNode.from_fluctuation hn ho mixed q i ht Z P (fun L => g L q) mg rep err).2)

/-- Assemble the headline's two finite-window statements with one fluctuation
input, for the slow three-node mixed experiment at its resonant time. -/
theorem windows_of_three (three : ∀ (Z : (L : ℕ) → Trajectories L),
    (∀ L,Physical ReLUPreRelease.target (Z L)) → ReLUNodeEvent.SmallError Z)
    {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed : Bool) : HeadlineReLU.physicalWindowLaw hn ho mixed := by
  intro Z P g mg rep q T ht
  apply from_fluctuation hn ho mixed q ht Z P g (fun L => mg L q) (fun L => rep L q)
  rintro rfl rfl _
  apply three Z
  intro L
  rw [ReLUPreReleaseStrip.target_eq]
  exact P L

end CircleFiniteWidth.ReLUPhysicalRate
