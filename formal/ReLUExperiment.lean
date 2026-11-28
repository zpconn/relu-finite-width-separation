module
public import FrozenEndpointMoment
public import StrataEndpointAudit
public import SmoothExceptional
import all StrataDynamics
import all StrataPalette
import all SmoothBias
import all FrozenEndpointMoment
import Mathlib.Tactic

/-! The two-rate live experiment at the same mirrored Gaussian seed. The
selection may depend on the full sample and may differ at the two rates. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real MirrorParity CircleFlowPath
open CircleStrataDynamics CircleStrataPalette CircleStrataEndpoint
open CircleFiniteWidth.SmoothCoercivity
open scoped Topology NNReal
namespace CircleFiniteWidth.ReLUExperiment

abbrev Sample := SmoothBias.Sample
abbrev Trajectories (L : ℕ) := Bool → Sample L → ℝ → State (L+L)
abbrev initial {L : ℕ} (z : Sample L) := FrozenEndpointMoment.mirrorState z
abbrev law (L : ℕ) := samples gaussianParam L

structure Physical {N L : ℕ} (y : Fin N → ℝ) (Z : Trajectories L) : Prop where
  initial : ∀ q z, Z q z 0 = ReLUExperiment.initial z
  measurable_state : ∀ q t, 0≤t → Measurable (fun z => Z q z t)
  flow : ∀ q z T, 0≤T → IsFlow (circleInput N) y (widthScale (L+L)) (SmoothBias.rate q) T (Z q z)

theorem physical_of_clarke {N L : ℕ} {y : Fin N → ℝ} {Z : Trajectories L}
    (init : ∀ q z, Z q z 0 = initial z) (meas : ∀ q t, 0≤t → Measurable (fun z => Z q z t))
    (ac : ∀ q z T, 0≤T → ∀ p, AbsolutelyContinuousOnInterval (fun t => Z q z t p) 0 T)
    (h : ∀ q z, ∀ᵐ t, 0≤t → curveVelocity (Z q z) t ∈ CirclePathSelection.essentialGradientHull
      (CirclePathSelection.negativeLossGradient (circleInput N) y (widthScale (L+L)) (SmoothBias.rate q)) (Z q z t)) :
    Physical y Z := by
  refine ⟨init,meas,fun q z T ht => flow_of_essential CirclePathSelection.circleInput_ne_zero (ac q z T ht) ?_⟩
  filter_upwards [h q z] with t hv
  rw [uIcc_of_le ht]
  exact fun hm => hv hm.1

theorem exists_physical {N L : ℕ} (y : Fin N → ℝ) : ∃ Z : Trajectories L, Physical y Z := by
  let : MeasurableSpace C(ℝ≥0,State (L+L)) := borel _
  let : BorelSpace C(ℝ≥0,State (L+L)) := ⟨rfl⟩
  choose f mf hf using fun q => CircleStrataFlowExistence.exists_borel_global_clarke_flow
    (L+L) y (SmoothBias.rate_pos q)
  let Z : Trajectories L := fun q z => CircleInclusionExistence.realPath (f q (initial z))
  have mi : Measurable (initial (L:=L)) :=
    (SmoothNetworkExistence.mirror_continuous L).measurable.comp (SmoothReadout.sampleEquiv L).symm.measurable
  refine ⟨Z,fun q z => ?_,fun q t _ => ?_,fun q z T ht => ((hf q (initial z)).2 T ht).1⟩
  · change f q (initial z) (Real.toNNReal 0) = initial z
    simpa using (hf q (initial z)).1
  · exact (continuous_eval_const (Real.toNNReal t) : Continuous (fun p : C(ℝ≥0,State (L+L)) =>
      p (Real.toNNReal t))).measurable.comp ((mf q).comp mi)

def readout {L : ℕ} (Z : Trajectories L) (q : Bool) (z : Sample L) (t : ℝ) :=
  circleReadout (widthScale (L+L)) none (Z q z t)

def endpoint {L : ℕ} (Z : Trajectories L) (q : Bool) (z : Sample L) :=
  limUnder atTop (readout Z q z)

def contrast {L : ℕ} (N : ℕ) (Z : Trajectories L) (z : Sample L) :=
  SmoothBias.paired N (fun q => endpoint Z q z)

def slope {L : ℕ} (N : ℕ) (Z : Trajectories L) := ∫ z, contrast N Z z ∂law L

/-- The population operator at initialization is the frozen ReLU operator.
The signed convention is population minus mean trained slope. -/
def shortfall {L N : ℕ} (y : Fin N → ℝ) (Z : Trajectories L) :=
  SmoothBias.reference .frozen y none - slope N Z

theorem endpoint_control {N : ℕ} (y : Fin N → ℝ) (hN : 0<N) (q : Bool) :
    ∃ B : ℝ, 0<B ∧ ∀ L : ℕ, 0<L → ∀ Z : Trajectories L, Physical y Z →
    Measurable (endpoint Z q) ∧ ∀ z, Tendsto (readout Z q z) atTop (𝓝 (endpoint Z q z)) ∧
      |endpoint Z q z| ≤ B*(1+(L+L:ℝ)+‖initial z‖)^37 := by
  obtain ⟨C,hC,H⟩ := live_physical_endpoint y hN (SmoothBias.rate_pos q)
  refine ⟨C,hC,?_⟩
  intro L hL Z phys
  have cc := fun z => H (L+L) (by omega) (Z q z) (phys.flow q z)
  obtain ⟨e,_,_,mr,_,bd⟩ := CircleStrataEndpointAudit.measurable_endpoints (Z q)
    (fun n => phys.measurable_state q n (Nat.cast_nonneg n)) cc
  have eq (z) : endpoint Z q z = circleReadout (widthScale (L+L)) none (e z) :=
    (bd z none).1.limUnder_eq
  refine ⟨?_,fun z => ?_⟩
  · simpa only [funext eq] using mr
  · rw [eq]
    exact ⟨(bd z none).1,by simpa only [radius,phys.initial,Nat.cast_add] using (bd z none).2⟩

theorem endpoint_rms {N : ℕ} (y : Fin N → ℝ) (hN : 0<N) (c : ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ L : ℕ, 0<L → ∀ Z : Trajectories L, Physical y Z →
      let D := fun z => c - contrast N Z z
      MemLp D 2 (law L) ∧ sqrt (∫ z, (D z)^2 ∂law L) ≤ K*(L:ℝ)^38 := by
  obtain ⟨B,hB,H⟩ := endpoint_control y hN false
  obtain ⟨C,hC,J⟩ := endpoint_control y hN true
  let A := |c|+(N:ℝ)^2*(B+C)
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A*4^37*sqrt (∫ p,MirroredMoments.weight p^(2*37) ∂gaussianParam),by positivity,?_⟩
  intro L hL Z hp
  apply FrozenEndpointMoment.mirrored_polynomial_rms hL 37 A hA
  · exact (measurable_const.sub (((H L hL Z hp).1.sub (J L hL Z hp).1).const_mul _)).aestronglyMeasurable
  · intro z
    let r := (1+(L+L:ℝ)+‖initial z‖)^37
    have base : (1:ℝ)≤1+(L+L:ℝ)+‖initial z‖ := by linarith [norm_nonneg (initial z),show 0≤(L:ℝ) by positivity]
    have hr : 1≤r := one_le_pow₀ base
    have h1 : |endpoint Z false z| ≤ B*r := ((H L hL Z hp).2 z).2
    have h2 : |endpoint Z true z| ≤ C*r := ((J L hL Z hp).2 z).2
    calc |c-contrast N Z z| ≤ |c| + |contrast N Z z| := abs_sub _ _
         _ ≤ |c| *r+(N:ℝ)^2*(B*r+C*r) := by
           apply add_le_add (le_mul_of_one_le_right (abs_nonneg _) hr)
           unfold contrast SmoothBias.paired
           rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
           exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) (sq_nonneg _)
         _ = A*r := by
           change |c| *r+(N:ℝ)^2*(B*r+C*r)=(|c|+(N:ℝ)^2*(B+C))*r
           rw [add_mul,mul_assoc,add_mul]

end CircleFiniteWidth.ReLUExperiment
