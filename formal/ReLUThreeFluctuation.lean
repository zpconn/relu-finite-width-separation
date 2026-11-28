module
public import ReLUPreReleaseAssembly
public import ReLUPreReleaseCancellation
public import ReLUPreReleaseMoving
public import ReLUNodeEvent
import all ReLUDriftReduction
import all ReLUPreReleaseStrip
import all ReLUNodeEvent
import all SmoothBias
import Mathlib.Tactic

/-! The finite-network residual error at the common population release time
vanishes in probability for every physical selection. The resulting physical
root separation uses no independence of the error and the static Gaussian term. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace CircleFiniteWidth.ReLUThreeFluctuation
open ReLUExperiment ReLUPreReleaseAssembly ReLUProjectedDrift ReLUMirroredLocalization
open ReLUPreReleaseReduction ReLUPreReleaseTransfer ReLUPhysicalRoots

theorem small_error (Z : (L : ℕ)→Trajectories L) (P : ∀ L, Physical ReLUPreRelease.target (Z L)) :
    ReLUNodeEvent.SmallError Z := by
  choose gate mg rep using fun L => ReLUProjectedDrift.borel_physical_gates (P L)
  let G : (L : ℕ) → Kernel L := fun L => Function.uncurry (gate L false)
  have mG (L) : Measurable (G L) := mg L false
  have yf (L) : Physical ReLUPreReleaseSample.y (Z L) := ReLUPreReleaseStrip.target_eq ▸ P L
  have rg (L z) : Represents ReLUPreRelease.target (1/2) (Z L false z) (fun t => G L (z,t)) := rep L false z
  have ry (L z) : Represents ReLUPreReleaseSample.y (SmoothBias.rate false) (Z L false z) (fun t => G L (z,t)) :=
    ReLUPreReleaseStrip.target_eq ▸ rep L false z
  intro δ hd
  apply fluctuation_parts Z P (fun L z => scoreSum z (fun t => G L (z,t))) _ _ _ hd
  · exact fun ε he => moving_probability Z P G mG rg he
  · exact (eventually_gt_atTop (0:ℕ)).mono (fun L hL => (scoreSum_integrable Z G mG ry hL).abs)
  · exact scoreSum_L1 Z yf G mG ry

theorem distinct_roots {i l : Fin 3} (res : ReLUResonanceRelease.Resonant i l) :
    ∃ d>0, ∀ Z : (L : ℕ)→Trajectories L, (∀ L, Physical ReLUPreRelease.target (Z L)) →
      Tendsto (fun L => (law L).real (rootEvent d i l (Z L))) atTop (𝓝 0) := by
  obtain ⟨d,hd,h⟩ := roots_separate_of_prerelease res
  exact ⟨d,hd,fun Z P => h Z P (small_error Z P)⟩

end CircleFiniteWidth.ReLUThreeFluctuation
