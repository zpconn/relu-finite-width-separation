module
public import ReLUStaticCentering
public import SmoothPopulationSlope
public import ReLUTargetModes
import all CircleInitializationConcentration
import all SmoothStaticAtom
import all SmoothPopulationSlope
import all CircleGridSpectrum
import all KappaSpectrumLimit
import all FiniteKappaMesh
import Mathlib.Tactic

/-! Exact zero-frequency normalization of the population slope used in the
live ReLU shortfall. Inputs are in radians, matrix entries in training time. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real MirrorParity CircleInitializationConcentration
open CircleGridSpectrum CircleFiniteMesh CircleFlowPath
namespace CircleFiniteWidth.ReLUPopulationConstants
open SmoothStaticAtom SmoothPopulationSlope SmoothCoercivity ReLUTubeProbability

theorem entries_integrable (N : ℕ) (τ : ℝ) : Integrable (entries N .frozen τ) gaussianParam :=
  ((MirroredMoments.weight_integrable_pow 2).const_mul (envelope 1 τ)).mono'
    (measurable_entries N .frozen τ).aestronglyMeasurable
    (ae_of_all _ fun p => entries_bound frozen_growth τ p)

theorem row {N : ℕ} [NeZero N] (τ : ℝ) : constantRow N .frozen τ=CircleSpectrum.k0 τ := by
  let e : (Fin N→ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have comm := ((e.comp (ContinuousLinearMap.snd ℝ _ _)).integral_comp_comm (entries_integrable N τ)).symm
  change (e.comp _) _=_ at comm
  change constantRow N .frozen τ = ∫ p, (1/(2*π))*
    ∫ a, raw .frozen τ p (anglePoint a) (circleGrid N 0) ∂angles ∂gaussianParam at comm
  rw [comm,←FrozenPopulation.split_law.integral_comp' (f:=FrozenPopulation.split)]
  simp_rw [live_raw]
  exact (integral_congr_ae (ae_of_all _ fun p => angle_units (fun x => weightedAtom τ x (circleGrid N 0) p))).trans (populationMeanRow_constant τ (0 : Fin N))

theorem rate {N : ℕ} [NeZero N] {τ : ℝ} (ht : 0≤τ) (hu : τ≤2) : constantRate N .frozen τ=rate0 N τ := by
  have mat (i j : Fin N) : (populationEntries N .frozen τ).1 i j=sampledMatrix τ i j := by
    let r : (Fin N→Fin N→ℝ) →L[ℝ] (Fin N→ℝ) := ContinuousLinearMap.proj i
    let e : (Fin N→ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have comm := ((e.comp (r.comp (ContinuousLinearMap.fst ℝ _ _))).integral_comp_comm (entries_integrable N τ)).symm
    change (populationEntries N .frozen τ).1 i j = ∫ p,raw .frozen τ p (circleGrid N i) (circleGrid N j) ∂gaussianParam at comm
    rw [comm,←FrozenPopulation.split_law.integral_comp' (f:=FrozenPopulation.split)]
    simp_rw [live_raw]
    exact congrFun (congrFun (populationGram_sampled (N:=N) τ) i) j
  simp only [constantRate,mat]
  exact (sampled_column τ ht hu (0:Fin N)).trans (by
    simpa [CircleKappaSpectrumLimit.aliasRate] using (rate0_alias (NeZero.pos N) ht hu).symm)

theorem slope {N : ℕ} [NeZero N] {τ : ℝ} (ht : 0≤τ) (hu : τ≤2) :
    populationSlope N .frozen τ none=CircleSpectrum.k0 τ/rate0 N τ := by
  rw [populationSlope,row,rate ht hu]

end CircleFiniteWidth.ReLUPopulationConstants
