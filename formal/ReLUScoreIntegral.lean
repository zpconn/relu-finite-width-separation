module
public import ReLUProjectedScores
public import ReLUObservedBounds
public import ReLUPhysicalPrefix
import all ReLUProjectedScores
import all ReLUObservedBounds
import all ReLUScoreContraction
import all ReLUPhysicalPrefix
import all ReLUFaceObserved
import all ReLUDriftReduction
import all MirroredMoments
import all SmoothCoercivity
import Mathlib.Tactic

/-! Gaussian integrability of the actual weighted branch scores and their finite
width sum. The outer localization can equivalently be put on each node score. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory CircleFlowPath
namespace CircleFiniteWidth.ReLUScoreIntegral
open ReLUExperiment ReLUProjectedDrift ReLUScoreContraction ReLUFaceObserved ReLUObservedBounds
open ReLUProjectedScores ReLUTubeMeasure ReLUTargetModes ReLUMirroredLocalization ReLUUniformTracking
open ReLUFluxTransfer SmoothCoercivity

def summand {N L : ℕ} (β : ℝ) (q : Bool) (g : Sample L → ℝ → Fin N → Fin (L+L) → ℝ)
    (j : Fin L) (i : Fin N) (p : Sample L × ℝ) :=
  (SmoothBias.rate q*(p.1 j).1^2/2)*integrand i β q (g p.1) p.1 j p.2

private theorem readout_sq {L : ℕ} (j : Fin L) : Integrable (fun z : Sample L => (z j).1^2) (law L) := by
  refine (measurePreserving_eval (fun _ : Fin L => gaussianParam) j).integrable_comp_of_integrable (g:=fun p : MirrorParity.Param => p.1^2) ?_
  have mi : Measurable (fun p : MirrorParity.Param => p.1^2) := by fun_prop
  apply (MirroredMoments.weight_integrable_pow 2).mono' mi.aestronglyMeasurable
  apply ae_of_all
  intro p
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc p.1^2 = |p.1|^2 := (sq_abs _).symm
       _ ≤ (MirroredMoments.weight p)^2 := by
         apply pow_le_pow_left₀ (abs_nonneg _)
         exact (norm_fst_le p).trans (by unfold MirroredMoments.weight;linarith)

theorem summand_integrable {N L : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (β : ℝ) (q : Bool)
    {T : ℝ} (ht : 0≤T) (Z : Trajectories L)
    (g : Sample L → ℝ → Fin N → Fin (L+L) → ℝ) (mg : Measurable (Function.uncurry g))
    (rep : ∀ z,Represents (target N β) (SmoothBias.rate q) (Z q z) (g z))
    (j : Fin L) (i : Fin N) :
    Integrable (summand β q g j i) (((law L).restrict (typicalSet (target N β) L)).prod (volume.restrict (Ioc 0 T))) := by
  let K := fun z : Sample L => SmoothBias.rate q*(z j).1^2/2
  let w := fun t : ℝ => 5*‖raw N (SmoothBias.rate q) β t‖
  have ci : Continuous w := by unfold w raw CircleKappa.decay; fun_prop
  have mI := integrand_measurable i β q mg j
  have mk : Measurable (fun p : Sample L × ℝ => K p.1) := by dsimp [K];fun_prop
  apply ReLUPhysicalPrefix.product_bound (mk.mul mI)
    ((((readout_sq j).const_mul _).div_const _).restrict)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (ci.intervalIntegrable (μ:=volume) 0 T))
  apply ae_of_all
  intro z
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,ae_restrict_of_ae (rep z)] with t hh gh
  have hh' : 0<t := hh.1
  have h := bounded_integrand hn ho β q i (g z) z j t (Z q z t) (gh hh').1
  have hk : 0≤K z := by have pos := SmoothBias.rate_pos q; dsimp [K];positivity
  change |K z*integrand i β q (g z) z j t|≤K z*w t
  rw [abs_mul,abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left h hk

theorem average_integrable {N L : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (β : ℝ) (q : Bool)
    {T : ℝ} (ht : 0≤T) (Z : Trajectories L)
    (g : Sample L → ℝ → Fin N → Fin (L+L) → ℝ) (mg : Measurable (Function.uncurry g))
    (rep : ∀ z,Represents (target N β) (SmoothBias.rate q) (Z q z) (g z)) :
    Integrable (fun p : Sample L × ℝ => scoreAverage β q p.1 (g p.1) p.2)
      (((law L).restrict (typicalSet (target N β) L)).prod (volume.restrict (Ioc 0 T))) :=
  (integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ =>
    summand_integrable hn ho β q ht Z g mg rep j i))).div_const _

/-- A node statistic at positive width, with the good event retained. -/
def scored {N : ℕ} [NeZero N] {n : ℕ} (i : Fin N) (β : ℝ) (q : Bool) (T : ℝ)
    (g : Sample (n+1) → ℝ → Fin N → Fin ((n+1)+(n+1)) → ℝ) :=
  ∫ z,mass (fun j z => (typicalSet (target N β) (n+1)).indicator
    (fun x => weightedScore i β q T (g x) x j) z) z ∂law (n+1)

theorem average_identity {N n : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (β : ℝ) (q : Bool)
    {T : ℝ} (ht : 0≤T) (Z : Trajectories (n+1))
    (g : Sample (n+1) → ℝ → Fin N → Fin ((n+1)+(n+1)) → ℝ) (mg : Measurable (Function.uncurry g))
    (rep : ∀ z,Represents (target N β) (SmoothBias.rate q) (Z q z) (g z)) :
    sqrt (2*((n+1:ℕ):ℝ))*(∫ z in typicalSet (target N β) (n+1), ∫ t in Ioc 0 T,
       scoreAverage β q z (g z) t ∂volume ∂law (n+1)) = ∑ i : Fin N,scored i β q T g := by
  let G := typicalSet (target N β) (n+1)
  let μ := (law (n+1)).restrict G
  let ν := volume.restrict (Ioc 0 T)
  let a := summand β q g
  let H := fun j i => ∫ p,a j i p ∂μ.prod ν
  have ai (j i) : Integrable (a j i) (μ.prod ν) := summand_integrable hn ho β q ht Z g mg rep j i
  have I (j i) : Integrable (fun z => weightedScore i β q T (g z) z j) μ := by
    have h := (ai j i).integral_prod_left
    simpa only [weightedScore,score,intervalIntegral.integral_of_le ht,a,summand,integral_const_mul] using h
  have eq (j i) : H j i=∫ z,weightedScore i β q T (g z) z j ∂μ := by
    rw [show H j i=∫ z,∫ t,a j i (z,t) ∂ν ∂μ from integral_prod _ (ai j i)]
    simp only [a,summand,weightedScore,score,intervalIntegral.integral_of_le ht,integral_const_mul,ν]
  have ni (i : Fin N) : scored i β q T g = (∑ j,H j i)/(((n+1:ℕ):ℝ)*physicalScale (n+1)) := by
    unfold scored mass
    rw [integral_div, integral_finsetSum _ (fun j _ => ((integrable_indicator_iff (typicalSet_measurable _ (Nat.succ_pos n))).2 (I j i)))]
    simp only [eq,integral_indicator (typicalSet_measurable _ (Nat.succ_pos n)),μ,G]
  have av := average_integrable hn ho β q ht Z g mg rep
  rw [←integral_prod _ av]
  simp only [ni,←Finset.sum_div,Finset.sum_comm (s:=Finset.univ (α:=Fin N)) (t:=Finset.univ (α:=Fin (n+1)))]
  change _*(∫ p,(∑ j,∑ i,a j i p)/((n+1:ℕ):ℝ) ∂μ.prod ν) = _
  rw [integral_div,integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => ai j i))]
  simp only [integral_finsetSum _ (fun i _ => ai _ i),H,physicalScale]
  rw [div_mul_eq_div_div,div_inv_eq_mul]
  ring

end CircleFiniteWidth.ReLUScoreIntegral
