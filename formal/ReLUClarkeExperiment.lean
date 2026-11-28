module
public import ReLUExperiment
import all StrataDynamics
import all StrataFlowExistence
import all FrozenEndpointMoment
import Mathlib.Tactic

/-! The physical shared-seed experiment specified directly by the Clarke
differential inclusion for the weighted finite-network loss gradient. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real CircleFlowPath CircleStrataDynamics CircleStrataPalette
open scoped Topology NNReal
namespace CircleFiniteWidth.ReLUClarkeExperiment
open ReLUExperiment

/-- Each width uses an arbitrary pair of globally defined, measurable
solutions on the same mirrored seed. The velocity lies in the closed convex
hull of essential limiting gradients of the actual weighted loss. -/
structure Selection {N L : ℕ} (y : Fin N → ℝ) (Z : Trajectories L) : Prop where
  start : ∀ q z, Z q z 0=initial z
  measurable_state : ∀ q t, 0≤t → Measurable (fun z => Z q z t)
  ac : ∀ q z T, 0≤T → ∀ p, AbsolutelyContinuousOnInterval (fun t => Z q z t p) 0 T
  inclusion : ∀ q z, ∀ᵐ t, 0≤t → curveVelocity (Z q z) t ∈
    CirclePathSelection.essentialGradientHull (CirclePathSelection.negativeLossGradient
      (circleInput N) y (widthScale (L+L)) (SmoothBias.rate q)) (Z q z t)

theorem Selection.physical {N L : ℕ} {y : Fin N → ℝ} {Z : Trajectories L}
    (h : Selection y Z) : Physical y Z :=
  physical_of_clarke h.start h.measurable_state h.ac h.inclusion

/-- Nonemptiness for every target and every width. The construction is a
Borel map of the complete seed even when the field has multiple solutions. -/
theorem exists_selection {N L : ℕ} (y : Fin N→ℝ) : ∃ Z : Trajectories L, Selection y Z := by
  let : MeasurableSpace C(ℝ≥0,State (L+L)) := borel _
  let : BorelSpace C(ℝ≥0,State (L+L)) := ⟨rfl⟩
  choose f mf hf using fun q => CircleStrataFlowExistence.exists_borel_global_clarke_flow
    (L+L) y (SmoothBias.rate_pos q)
  let Z : Trajectories L := fun q z => CircleInclusionExistence.realPath (f q (initial z))
  have mi : Measurable (initial (L:=L)) :=
    (SmoothNetworkExistence.mirror_continuous L).measurable.comp (SmoothReadout.sampleEquiv L).symm.measurable
  refine ⟨Z,fun q z => ?_,fun q t _ => ?_,fun q z T ht => ((hf q (initial z)).2 T ht).1.ac,?_⟩
  · change f q (initial z) (Real.toNNReal 0)=initial z
    simpa using (hf q (initial z)).1
  · exact (continuous_eval_const (Real.toNNReal t) : Continuous (fun p : C(ℝ≥0,State (L+L)) =>
      p (Real.toNNReal t))).measurable.comp ((mf q).comp mi)
  · intro q z
    have alln := ae_all_iff.2 (fun n : ℕ => ((hf q (initial z)).2 n (Nat.cast_nonneg n)).2)
    filter_upwards [alln] with t h ht
    obtain ⟨n,hn⟩ := exists_nat_ge t
    obtain ⟨v,hv,hd⟩ := h n ⟨ht,hn⟩
    have he : curveVelocity (Z q z) t=v := funext (fun k => (hasDerivAt_pi.mp hd k).deriv)
    exact he ▸ hv

theorem every_seed_endpoint {N L : ℕ} (hn : 0<N) (hL : 0<L) {y : Fin N → ℝ}
    {Z : Trajectories L} (s : Selection y Z) (q : Bool) :
    Measurable (endpoint Z q) ∧ ∀ z,Tendsto (readout Z q z) atTop (𝓝 (endpoint Z q z)) := by
  obtain ⟨_,_,h⟩ := endpoint_control y hn q
  exact ⟨(h L hL Z s.physical).1,fun z => ((h L hL Z s.physical).2 z).1⟩

theorem integrable_contrast {N L : ℕ} (hn : 0<N) (hL : 0<L) {y : Fin N → ℝ}
    {Z : Trajectories L} (s : Selection y Z) : Integrable (contrast N Z) (law L) := by
  obtain ⟨_,_,h⟩ := endpoint_rms y hn 0
  apply ((h L hL Z s.physical).1.integrable (by norm_num)).neg.congr
  exact ae_of_all _ fun z => by change -(0-contrast N Z z)=_; ring

end CircleFiniteWidth.ReLUClarkeExperiment
