module
public import ReLUObservedTransfer
public import ReLUObservedMesh
public import ReLUCanonicalL1
public import ReLUSplitEvent
import all ReLUHeadlinePrefix
import all ReLUHeadlineMarks
import all ReLUMixedCanonical
import all ReLUGaussianFlux
import all ReLUFluxTransfer
import all ReLUObservedBounds
import all ReLUMirroredLocalization
import all ReLURegularMarkCases
import Mathlib.Tactic

/-! Convergence of each genuine signed, localized node observable to the
deterministic physical-response mesh, in both mean and mean absolute error. -/
@[expose] public section
noncomputable section
open Filter Real Set MeasureTheory CircleFiniteMesh
open scoped Topology
namespace CircleFiniteWidth.ReLUPhysicalNode
open ReLUExperiment ReLUTubeMeasure ReLUMirroredLocalization ReLUUniformTracking ReLUTargetModes
open ReLUFaceObserved ReLUObservedBounds ReLUObservedTransfer ReLUFluxTransfer ReLUFixedMark
open ReLUGaussianFlux ReLUHeadlinePrefix ReLUHeadlineMarks

theorem from_common {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (i : Fin N)
    (mixed q : Bool) {T : ℝ} (ht : 0≤T) (f : Mesh N mixed (SmoothBias.rate q))
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (labels N mixed) (Z L))
    (g : (L : ℕ) → Gates N L) (mg : ∀ L,Measurable (g L).uncurry)
    (hg : ∀ L z,ReLUProjectedDrift.Represents (labels N mixed) (SmoothBias.rate q) (Z L q z) (g L z))
    (H : (L : ℕ) → Set (Sample L)) (mH : ∀ L,0<L → MeasurableSet (H L))
    (rare : Tendsto (fun L => (law L).real (H L)ᶜ) atTop (𝓝 0))
    (loc : ∀ L,H L⊆typicalSet (labels N mixed) L)
    (stable : ∀ᵐ p ∂limitingMarks, ∀ η : ℝ,0<η → ∀ᶠ n : ℕ in atTop,
      ∀ j z,z∈H (n+1) → mark (angle N i) z j=p →
        |difference i (amplitude mixed) q T (asFace f i) (g (n+1)) j z|≤η) :
    let A := fun (n : ℕ) (j : Fin (n+1)) (z : Sample (n+1)) => localized i (amplitude mixed) q T (g (n+1)) z j
    Tendsto (fun n => ∫ z,|mass (A n) z-markedNode f i T| ∂law (n+1)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z,mass (A n) z ∂law (n+1)) atTop (𝓝 (markedNode f i T)) := by
  intro A
  let β := amplitude mixed
  let C := radiusFactor (labels N mixed)
  let K := factor i β q T
  let θ := angle N i
  let F := markFlux (SmoothBias.rate q) (fun d => prefixLabel (f i d) T)
  have eq : markFlux (SmoothBias.rate q) (fun d => prefixLabel ((asFace f i) d) T)=F := by simp only [prefix_asFace,F]
  obtain ⟨l1,mean⟩ := physical_score_transfer hn ho i β q ht (asFace f i) Z P g mg hg
    (fun n => H (n+1)) (fun n => mH _ (Nat.succ_pos n)) (rare.comp (tendsto_add_atTop_nat 1))
    (fun n => loc (n+1)) stable
  simp only [eq] at l1 mean
  refine ⟨?_,mean⟩
  have kp : 0≤K := factor_nonneg ..
  have hc : 0≤C := by have := contraction_pos (NeZero.pos N);have h : 0 ≤ initialSize (labels N mixed) := norm_nonneg _;unfold C radiusFactor;positivity
  have r := ReLUMixedCanonical.rates_pos hn ho (rate_cases q)
  have m : Measurable F := flux_meas _ (fun d => prefixLabel_meas (f i d) ht)
  have fi : Integrable F limitingMarks := integrable_markFlux _ (SmoothBias.rate_pos q) (fun d => prefixLabel_meas (f i d) ht)
    (fun d => prefixLabel_integrable (f i d) r.1 r.2 ht)
  have conc := (canonical_L1 θ F m fi).comp (tendsto_add_atTop_nat 1)
  have total := l1.add conc
  rw [zero_add] at total
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ total
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (observed_majorant hn ho i β q ht)] with n major
  have bound := major (Z _) (P _) (g _) (mg _) (hg _)
  have ia (j : Fin (n+1)) : Integrable (A n j) (law (n+1)) := by
    apply (input_integrable (θ:=θ) ((cylinder_meas C).const_mul K) ((ReLUObservedBounds.cylinder_integrable hc).const_mul K)
      (Nat.succ_pos n) j).mono' (measurable_localized (Nat.succ_pos n) i β q ht (mg _) j).aestronglyMeasurable
    exact ae_of_all _ fun z => bound z j
  have is := statistic_integrable (θ:=θ) m fi (Nat.succ_pos n)
  have iu : Integrable (fun z => |mass (A n) z-statistic θ F z|) (law (n+1)) := ((mass_integrable n ia).sub is).abs
  have iv : Integrable (fun z => |statistic θ F z-markedNode f i T|) (law (n+1)) := (is.sub (integrable_const _)).abs
  change _≤(∫ z,|mass (A n) z-statistic θ F z| ∂law (n+1))+∫ z,|statistic θ F z-markedNode f i T| ∂law (n+1)
  rw [←integral_add iu iv]
  apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (iu.add iv)
  exact ae_of_all _ fun z => abs_sub_le _ _ _

/-- Direct unconditional limit on every constant-target grid, and on every
mixed grid/rate where the symmetric late release cannot occur. -/
theorem regular {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (i : Fin N)
    (mixed q : Bool) {T : ℝ} (ht : 0≤T) (reg : ∀ d,¬IsLate i d mixed q T)
    (f : Mesh N mixed (SmoothBias.rate q))
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (labels N mixed) (Z L))
    (g : (L : ℕ) → Gates N L) (mg : ∀ L,Measurable (g L).uncurry)
    (hg : ∀ L z,ReLUProjectedDrift.Represents (labels N mixed) (SmoothBias.rate q) (Z L q z) (g L z)) :
    let A := fun (n : ℕ) (j : Fin (n+1)) (z : Sample (n+1)) => localized i (amplitude mixed) q T (g (n+1)) z j
    Tendsto (fun n => ∫ z,|mass (A n) z-markedNode f i T| ∂law (n+1)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z,mass (A n) z ∂law (n+1)) atTop (𝓝 (markedNode f i T)) := by
  apply from_common hn ho i mixed q ht f Z P g mg hg (typicalSet (labels N mixed))
    (fun _ h => typicalSet_measurable _ h) (ReLUSplitEvent.typical_failure_zero _) (fun _ => Subset.rfl)
  exact (uniform_regular_marks hn ho i mixed q ht (asFace f i) Z P g
    (fun L z => (mg L).comp measurable_prodMk_left) hg).mono fun p h => h (reg _)

end CircleFiniteWidth.ReLUPhysicalNode
