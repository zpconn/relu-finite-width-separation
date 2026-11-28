module
public import ReLUObservedBounds
public import ReLUScoreContraction
public import ReLURegularMarkCases
public import ReLUHeadlineMarks
import all ReLUFluxTransfer
import all ReLUMirroredLocalization
import all ReLUUniformTracking
import all ReLUFaceSamples
import all ReLUFixedMark
import all ReLUGaussianFlux
import all ReLUCanonicalPrimitive
import all ReLUHeadlineMarks
import all ReLUHeadlinePrefix
import all ReLUMixedCanonical
import all ReLUTubeMeasure
import all CircleTangentDrift
import Mathlib.Tactic

/-! Full Gaussian cutoff removal for the actually observed, unmasked paired
gate score. The localization indicator agrees with the signed endpoint
reduction and may depend on the complete trained sample. -/
@[expose] public section
noncomputable section
open Filter Real Set MeasureTheory CircleFlowPath CircleTangentDrift CircleFiniteMesh
open scoped Topology
namespace CircleFiniteWidth.ReLUObservedTransfer
open ReLUExperiment ReLUTubeMeasure ReLUMirroredLocalization ReLUUniformTracking ReLUTargetModes
open ReLUFaceObserved ReLUFaceSamples ReLUObservedBounds ReLUFluxTransfer ReLUFixedMark
open ReLUGaussianFlux ReLUBulkExpectation ReLUCutoff ReLUHeadlinePrefix

def localized {N L : ℕ} [NeZero N] (i : Fin N) (β : ℝ) (q : Bool) (T : ℝ) (g : Gates N L)
    (z : Sample L) (j : Fin L) :=
  (typicalSet (target N β) L).indicator (fun x => weightedScore i β q T (g x) x j) z

theorem measurable_localized {N L : ℕ} [NeZero N] (hL : 0<L) (i : Fin N) (β : ℝ) (q : Bool) {T : ℝ}
    (ht : 0≤T) {g : Gates N L} (mg : Measurable g.uncurry) (j : Fin L) :
    Measurable (fun z => localized i β q T g z j) :=
  (weightedScore_measurable i β q ht mg j).indicator (typicalSet_measurable _ hL)

theorem observed_majorant {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (i : Fin N) (β : ℝ) (q : Bool)
    {T : ℝ} (ht : 0≤T) :
    ∀ᶠ L : ℕ in atTop, ∀ Z : Trajectories L, Physical (target N β) Z → ∀ g : Gates N L,
      Measurable g.uncurry → (∀ z, ReLUProjectedDrift.Represents (target N β) (SmoothBias.rate q) (Z q z) (g z)) →
      ∀ z j, |localized i β q T g z j| ≤ factor i β q T*cylinder (radiusFactor (target N β)) (mark (angle N i) z j) := by
  let y := target N β
  let C := radiusFactor y
  have hc : 0≤C := by have := contraction_pos (NeZero.pos N);have h : 0 ≤ initialSize y := norm_nonneg _;unfold C radiusFactor;positivity
  have scale (L) : radius y L=C*physicalScale L := by simp [radius,C,physicalScale,Nat.cast_add,two_mul,div_eq_mul_inv]
  have small : ∀ᶠ L : ℕ in atTop, C*physicalScale L≤1/2 := by
    have ez := scale_limits.2.1.const_mul C
    rw [mul_zero] at ez
    exact ez.eventually_le_const (by norm_num)
  filter_upwards [typical_localization hn ho y,small] with L loc hs
  intro Z P g mg rep z j
  let p := mark (angle N i) z j
  let K := factor i β q T
  have kpos : 0≤K := factor_nonneg ..
  have non : 0≤K*cylinder C p := mul_nonneg kpos (cylinder_nonneg _ _)
  change |(typicalSet y L).indicator _ z|≤K*cylinder C p
  by_cases hz : z∈typicalSet y L
  · rw [indicator_of_mem hz]
    by_cases marked' : i∈marked (circleInput N) (radius y L) (z j)
    · have wide := wide_of_marked i z j hc hs ((scale L) ▸ marked')
      have weight : (z j).1^2 ≤ markWeight p.1^2 := by
        have eq : (z j).1=p.1.1 := by simp [p,mark,shrink,faceChart_coords]
        rw [eq,←sq_abs p.1.1]
        apply pow_le_pow_left₀ (abs_nonneg _) _ 2
        unfold markWeight;linarith only [abs_nonneg p.1.2]
      have range : ∀ᵐ t ∂volume.restrict (Ioc 0 T),∀ l n,g z t l n∈Icc (0:ℝ) 1 := by
        filter_upwards [ae_restrict_of_ae (rep z),ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hs ht'
        exact fun l n => ⟨((hs ht'.1).1 l n).1,((hs ht'.1).1 l n).2.1⟩
      exact (weightedScore_bound i β q ht (mg.comp measurable_prodMk_left) z j range).trans
        ((mul_le_mul_of_nonneg_left weight kpos).trans_eq (by rw [ReLUObservedBounds.cylinder,indicator_of_mem wide]))
    · have zero : ∀ᵐ t ∂volume.restrict (Ioc 0 T),integrand i β q (g z) z j t=0 := by
        filter_upwards [ae_restrict_of_ae (rep z),ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hr hv
        apply ReLUScoreContraction.integrand_off _ _ _ _ _ _ _ _ (Z q z t) ((hr hv.1).1) _ marked'
        rw [←P.initial q z]
        exact (loc Z P z hz q T ht).tube t ⟨hv.1.le,hv.2⟩
      have nul := integral_congr_ae zero
      simp only [integral_zero] at nul
      simpa only [weightedScore,score,intervalIntegral.integral_of_le ht,nul,mul_zero,abs_zero] using non
  · simpa only [indicator_of_notMem hz,abs_zero] using non

/-- The canonical profile and the matched physical network may use an
additional rare event to resolve a late repelling face. The localization
appearing in the observable itself is the usual full typical set. -/
theorem physical_score_transfer {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (i : Fin N)
    (β : ℝ) (q : Bool) {T : ℝ} (ht : 0≤T) (f : ∀ d,Face β q i d)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (target N β) (Z L))
    (g : (L : ℕ) → Gates N L) (mg : ∀ L,Measurable (g L).uncurry)
    (hg : ∀ L z,ReLUProjectedDrift.Represents (target N β) (SmoothBias.rate q) (Z L q z) (g L z))
    (H : (n : ℕ) → Set (PositiveSample n)) (mH : ∀ n, MeasurableSet (H n))
    (rare : Tendsto (fun n => (law (n+1)).real (H n)ᶜ) atTop (𝓝 0))
    (loc : ∀ n,H n⊆typicalSet (target N β) (n+1))
    (stable : ∀ᵐ p ∂limitingMarks, ∀ η : ℝ,0<η → ∀ᶠ n : ℕ in atTop,
      ∀ j z,z∈H n → mark (angle N i) z j=p → |difference i β q T f (g (n+1)) j z|≤η) :
    let A := fun (n : ℕ) (j : Fin (n+1)) (z : Sample (n+1)) => localized i β q T (g (n+1)) z j
    let F := markFlux (SmoothBias.rate q) (fun d => prefixLabel (f d) T)
    Tendsto (fun n => ∫ z, |mass (A n) z-statistic (angle N i) F z| ∂law (n+1)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z,mass (A n) z ∂law (n+1)) atTop (𝓝 (density 0*∫ p,F p ∂limitingMarks)) := by
  intro A F
  let C := radiusFactor (target N β)
  have hc : 0≤C := by have := contraction_pos (NeZero.pos N);have h : 0 ≤ initialSize (target N β) := norm_nonneg _;unfold C radiusFactor;positivity
  let K := factor i β q T
  have kp : 0≤K := factor_nonneg ..
  have rates := ReLUMixedCanonical.rates_pos hn ho (rate_cases q)
  have mf (d) : Measurable (prefixLabel (f d) T) := prefixLabel_meas _ ht
  apply score_transfer (angle N i) A (fun n j => measurable_localized (by omega) i β q ht (mg _) j)
    F (flux_meas _ mf) (integrable_markFlux _ (SmoothBias.rate_pos q) mf (fun d => prefixLabel_integrable _ rates.1 rates.2 ht))
    H mH rare (fun p => K*cylinder C p) ((cylinder_meas _).const_mul _) ((cylinder_integrable hc).const_mul _)
    (fun p => mul_nonneg kp (cylinder_nonneg _ p))
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually (observed_majorant hn ho i β q ht)] with n h
    exact fun j z => h (Z _) (P _) (g _) (mg _) (hg _) z j
  · intro M
    filter_upwards [stable] with p hp _
    intro η hη
    filter_upwards [hp η hη] with n hn
    intro j z hz h
    have a := hn j z hz h
    simpa only [A,localized,indicator_of_mem (loc n hz),difference,F,h] using a

end CircleFiniteWidth.ReLUObservedTransfer
