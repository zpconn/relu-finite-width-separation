module
public import ReLUPreReleaseTransfer
public import ReLUCanonicalL1
import all ReLUPreReleaseTransfer
import all ReLUPreReleaseSample
import all ReLUPreReleaseStrip
import all MirroredMoments
import all SmoothCoercivity
import Mathlib.Tactic

/-! Cancellation of the normalized actual pre-release gate forcing in
absolute mean, after summing over the three physical orientations. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory CircleFiniteMesh
open scoped Topology
namespace CircleFiniteWidth.ReLUPreReleaseTransfer
open ReLUExperiment ReLUPreReleaseFaces ReLUPreReleaseSample ReLUPreReleaseSelected ReLUPreReleaseStrip
open ReLUPreReleaseMarkedScore ReLUPreReleaseReduction ReLUFluxTransfer ReLUTubeMeasure
open ReLUBulkExpectation ReLUMirroredLocalization ReLUUniformTracking ReLUProjectedDrift

theorem sample_int (G : (L : ℕ)→Kernel L) (mg : ∀ L,Measurable (G L))
    (bd : ∀ L z,∀ᵐ t : ℝ,0<t → ∀ l j, |G L (z,t) l j|≤1) (n : ℕ) (i : Fin 3) (d : Bool) (j : Fin (n+1)) :
    Integrable (sampleScore G i d n j) (law (n+1)) := by
  have it : Integrable (fun z : Sample (n+1) => MirroredMoments.weight (z j)^2) (law (n+1)) :=
    (measurePreserving_eval (fun _ : Fin (n+1) => SmoothCoercivity.gaussianParam) j).integrable_comp_of_integrable
      (MirroredMoments.weight_integrable_pow 2)
  apply (it.mul_const (8*T)).mono' (sample_meas G mg i d n j).aestronglyMeasurable
  filter_upwards with z
  have tz : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le
  have hh : |(z j).1|≤MirroredMoments.weight (z j) :=
    (le_max_left _ _ : ‖(z j).1‖ ≤ max ‖(z j).1‖ ‖(z j).2‖).trans (by unfold MirroredMoments.weight;change _ ≤ 1+max _ _;linarith)
  change |(1/4:ℝ)*(z j).1^2 * score i d z j _| ≤ _
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(1/4:ℝ)*(z j).1^2)]
  exact mul_le_mul (by nlinarith only [mul_self_le_mul_self (abs_nonneg (z j).1) hh,sq_abs (z j).1,sq_nonneg (z j).1])
    (score_bound i d z j _ (bd _ _)) (abs_nonneg _) (sq_nonneg _)

theorem normalized_sum (G : (L : ℕ)→Kernel L) (n : ℕ) (z : Sample (n+1)) :
    widthRoot (n+1)*scoreSum z (fun t => G _ (z,t))=∑ d : Bool,∑ i : Fin 3,mass (sampleScore G i d n) z := by
  have rs : widthRoot (n+1)=(physicalScale (n+1))⁻¹ := by simp [widthRoot,physicalScale,Nat.cast_add,two_mul]
  simp only [scoreSum,mass,sampleScore,←Finset.sum_div,rs]
  norm_num only [show (1/2/2:ℝ)=1/4 by norm_num,Fintype.sum_bool,Fin.sum_univ_three,mul_add,Finset.sum_add_distrib]
  ring

theorem scoreSum_integrable (Z : (L : ℕ)→Trajectories L)
    (G : (L : ℕ)→Kernel L) (mg : ∀ L,Measurable (G L))
    (rep : ∀ L z,Represents y (SmoothBias.rate false) (Z L false z) (fun t => G L (z,t)))
    {L : ℕ} (hL : 0<L) :
    Integrable (fun z => widthRoot L * scoreSum z (fun t => G L (z,t))) (law L) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  simp only [normalized_sum]
  apply integrable_finsetSum;intro d _
  apply integrable_finsetSum;intro i _
  apply mass_integrable n
  exact sample_int G mg (fun L z => (rep L z).mono fun t h ht l j => (abs_of_nonneg ((h ht).1 l j).1).trans_le ((h ht).1 l j).2.1) n i d

/-- The Gaussian orientation cancellation holds for the interacting finite
sample at its physical width scale, for every Borel selection of trajectories
and of compatible gates. The statement integrates over all seed draws. -/
theorem scoreSum_L1 (Z : (L : ℕ)→Trajectories L) (P : ∀ L,Physical y (Z L))
    (G : (L : ℕ)→Kernel L) (mg : ∀ L,Measurable (G L))
    (rep : ∀ L z,Represents y (SmoothBias.rate false) (Z L false z) (fun t => G L (z,t))) :
    Tendsto (fun L => ∫ z, |widthRoot L * scoreSum z (fun t => G L (z,t))| ∂law L) atTop (𝓝 0) := by
  obtain ⟨X,H,mx,lx⟩ := exists_population
  let κ := fun i d => density 0*(∫ p,limitScore X i d p ∂limitingMarks)
  have cancel (d : Bool) : ∑ i : Fin 3,κ i d=0 := by
    dsimp [κ];rw [←Finset.mul_sum]
    rw [show (∑ i : Fin 3,∫ p,limitScore X i d p ∂limitingMarks)=0 from population_cancellation X H d _ weighted_even,mul_zero]
  have bd := fun L z => (rep L z).mono fun t h ht l j => (abs_of_nonneg ((h ht).1 l j).1).trans_le ((h ht).1 l j).2.1
  have im (n : ℕ) (i : Fin 3) (d : Bool) := mass_integrable n (sample_int G mg bd n i d)
  have ir (n : ℕ) (i : Fin 3) (d : Bool) := statistic_integrable (θ:=angle 3 i)
    (limit_meas X mx i d) (limit_int X mx lx i d) (Nat.succ_pos n)
  let D := fun n i d (z : Sample (n+1)) => |mass (sampleScore G i d n) z-κ i d|
  have single (i d) : Tendsto (fun n => ∫ z,D n i d z ∂law (n+1)) atTop (𝓝 0) := by
    have act := replace_L1 X H mx lx Z P G mg rep i d
    have can := (canonical_L1 (angle 3 i) _ (limit_meas X mx i d) (limit_int X mx lx i d)).comp (tendsto_add_atTop_nat 1)
    apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) _ (by simpa using act.add can)
    filter_upwards with n
    apply (integral_mono ((im n i d).sub (integrable_const _)).abs
      (((im n i d).sub (ir n i d)).abs.add (((ir n i d).sub (integrable_const _)).abs)) (fun z =>
        abs_sub_le (mass (sampleScore G i d n) z) (statistic (angle 3 i) (limitScore X i d) z) (κ i d))).trans_eq
    exact integral_add ((im n i d).sub (ir n i d)).abs (((ir n i d).sub (integrable_const _)).abs)
  have both := tendsto_finsetSum Finset.univ (fun d _ => tendsto_finsetSum Finset.univ (fun i _ => single i d))
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) _ (by simpa using both)
  filter_upwards with n
  have funint (i d) : Integrable (D n i d) (law (n+1)) := ((im n i d).sub (integrable_const _)).abs
  have pt (z : Sample (n+1)) : |widthRoot (n+1)*scoreSum z (fun t => G _ (z,t))| ≤ ∑ d : Bool,∑ i : Fin 3,D n i d z := by
    rw [normalized_sum]
    have e (d : Bool) : (∑ i : Fin 3,mass (sampleScore G i d n) z)=∑ i : Fin 3,(mass (sampleScore G i d n) z-κ i d) := by rw [Finset.sum_sub_distrib,cancel,sub_zero]
    simp_rw [e]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun d _ => Finset.abs_sum_le_sum_abs ..)
  have mono := integral_mono (scoreSum_integrable Z G mg rep (Nat.succ_pos n)).abs
    (integrable_finsetSum _ fun d _ => integrable_finsetSum _ fun i _ => funint i d) pt
  exact mono.trans_eq (by rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ (fun i _ => funint i d))];simp_rw [integral_finsetSum _ (fun i _ => funint i _)];rw [Fintype.sum_bool])
end CircleFiniteWidth.ReLUPreReleaseTransfer
