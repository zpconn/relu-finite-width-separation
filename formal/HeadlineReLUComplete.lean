module
public import HeadlineReLU
public import ReLUPhysicalRate
public import ReLUThreeFluctuation
import Mathlib.Tactic

/-! The unconditional fixed odd-grid statement for moving ReLU gates, at the
infinite-time endpoint of each full finite network. -/
@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace CircleFiniteWidth.HeadlineReLU
open ReLUExperiment

/-- Both mixed and constant target laws for every measurable global Clarke
selection, their strict signs, the two distinct normalized limits, and the
vanishing linear and strictly negative quadratic gate moments of pure sliding. -/
theorem coupled_law : CoupledLaw :=
  assemble (ReLUPhysicalRate.windows_of_three ReLUThreeFluctuation.small_error)

/-- Literal signed Gaussian endpoint shortfall for the mixed target. -/
theorem mixed_endpoint {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N)
    (Z : (L : ℕ) → Trajectories L)
    (sel : ∀ L, ReLUClarkeExperiment.Selection (fun i : Fin N => 1+cos (CircleFiniteMesh.angle N i)) (Z L)) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*
      shortfall (fun i : Fin N => 1+cos (CircleFiniteMesh.angle N i)) (Z L)) atTop (𝓝 (kappaMirMixed N)) := by
  have h := coupled_law.mixed N hn ho Z sel
  rw [←funext (labels_mixed N)]
  simpa only [shortfall_eq hn ho true] using h

/-- Literal signed Gaussian endpoint shortfall for the constant target. -/
theorem constant_endpoint {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N)
    (Z : (L : ℕ) → Trajectories L)
    (sel : ∀ L, ReLUClarkeExperiment.Selection (fun _ : Fin N => 1) (Z L)) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*
      shortfall (fun _ : Fin N => 1) (Z L)) atTop (𝓝 (kappaMirConst N)) := by
  have h := coupled_law.constant N hn ho Z sel
  rw [←funext (labels_constant N)]
  simpa only [shortfall_eq hn ho false] using h

/-- In total physical width units, the signed bias times width tends to
positive infinity for each target and every measurable selection. -/
theorem separation {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed : Bool)
    (Z : (L : ℕ) → Trajectories L) (sel : ∀ L, ReLUClarkeExperiment.Selection (ReLUHeadlinePrefix.labels N mixed) (Z L)) :
    Tendsto (fun L : ℕ => (2*(L:ℝ))*(populationReference N-slope N (Z L))) atTop atTop := by
  cases mixed with
  | true =>
    apply inverse_width_diverges ((coupled_law.positive N hn ho).1) (coupled_law.mixed N hn ho)
    rwa [←funext (labels_mixed N)]
  | false =>
    apply inverse_width_diverges ((coupled_law.positive N hn ho).2) (coupled_law.constant N hn ho)
    rwa [←funext (labels_constant N)]

/-- Both reflected resonances share one measurable typical seed event.
Its complement has vanishing Gaussian probability, and it excludes
coincident physical roots for either pair on a fixed reference neighborhood. -/
theorem common_split_event (Z : (L : ℕ) → Trajectories L)
    (phys : ∀ L, Physical ReLUPreRelease.target (Z L)) :
    ∃ d>0, ∃ G : (L : ℕ) → Set (Sample L), (∀ L,MeasurableSet (G L)) ∧
      Tendsto (fun L => (law L).real (G L)ᶜ) atTop (𝓝 0) ∧
      ∀ L z, z∈G L → z∈ReLUUniformTracking.typicalSet (ReLUTargetModes.target 3 1) L ∧
        ∀ i l, ReLUResonanceRelease.Resonant i l → z∉ReLUPhysicalRoots.rootEvent d i l (Z L) :=
  ReLUSplitEvent.joint_event Z phys (ReLUThreeFluctuation.small_error Z phys)

end CircleFiniteWidth.HeadlineReLU
