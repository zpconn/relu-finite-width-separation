module
public import ReLUWindowContraction
public import ReLUScoreIntegral
public import ReLUHeadlineMarks
import all ReLUWindowContraction
import all ReLUScoreIntegral
import all ReLUPhysicalPrefix
import all ReLUDriftReduction
import all ReLUPopulationReplacement
import all ReLUProjectedScores
import all ReLUHeadlineMarks
import all ReLUHeadlinePrefix
import all ReLUMixedCanonical
import Mathlib.Tactic

/-! The signed one-rate window normalized by the full physical width. After
the moving angular-row term vanishes the surviving Gram contraction has
coefficient minus one discrete mean-mode projection divided by grid size. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace CircleFiniteWidth.ReLUOneRatePrefix
open ReLUExperiment ReLUPopulationReplacement ReLUProjectedDrift ReLUPhysicalPrefix
open ReLUTargetModes ReLUWindowContraction ReLUScoreIntegral ReLUProjectedScores
open ReLUHeadlinePrefix ReLUHeadlineMarks ReLUUniformTracking ReLUTubeMeasure

def error {N L : ℕ} [NeZero N] (β : ℝ) (q : Bool) (Z : Trajectories L) (g : GateFamily N L) (T : ℝ) :=
  integrate (target N β) T (fun p => |gramDensity β q (initial p.1) (Z q p.1 p.2) (g q p.1 p.2) p.2 -
    (weight N (SmoothBias.rate q)/(N:ℝ))*scoreAverage β q p.1 (g q p.1) p.2|)

theorem physical_gram_error {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (β : ℝ) (q : Bool) (T : ℝ) (ht : 0≤T)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (target N β) (Z L))
    (g : (L : ℕ) → GateFamily N L)
    (rep : ∀ L z,Represents (target N β) (SmoothBias.rate q) (Z L q z) (g L q z)) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*error β q (Z L) (g L) T) atTop (𝓝 0) := by
  cases N with
  | zero => omega
  | succ n =>
    have h := prefix_mean n hn ho β T ht q Z P (fun L => g L q) (fun L z _ => rep L z)
    rw [weight_actual n hn ho q] at h
    exact h

/-- Direct insertion of the signed sample scores, retaining the full common event. -/
theorem limit_of_node_means {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed : Bool) (q : Bool) (T : ℝ) (ht : 0≤T)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L,Physical (labels N mixed) (Z L))
    (g : (L : ℕ) → GateFamily N L) (mg : ∀ L, Measurable (Function.uncurry (g L q)))
    (rep : ∀ L z,Represents (labels N mixed) (SmoothBias.rate q) (Z L q z) (g L q z))
    (f : Mesh N mixed (SmoothBias.rate q))
    (node : ∀ i, Tendsto (fun n : ℕ => scored i (amplitude mixed) q T (g (n+1) q)) atTop (𝓝 (markedNode f i T))) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*single (labels N mixed) (Z L) (g L) q T)
      atTop (𝓝 (-singlePrefix f T/(N:ℝ)^2)) := by
  let β := amplitude mixed
  let y := labels N mixed
  let τ := SmoothBias.rate q
  let k := weight N τ/(N:ℝ)
  let w := fun L : ℕ => sqrt (2*(L:ℝ))
  let F := fun L (p : Sample L × ℝ) => populationDefect y q (initial p.1) (Z L q p.1 p.2) p.2 (g L q p.1 p.2)
  let R := fun L => radial (N:=N) β q (Z L)
  let A := fun L (p : Sample L × ℝ) => gramDensity β q (initial p.1) (Z L q p.1 p.2) (g L q p.1 p.2) p.2
  let S := fun L (p : Sample L × ℝ) => scoreAverage β q p.1 (g L q p.1) p.2
  have eg := physical_gram_error hn ho β q T ht Z P g rep
  have rad := radial_window hn ho β q T ht Z P
  have cS : Tendsto (fun L : ℕ => w L*integrate y T (S L)) atTop (𝓝 (∑ i,markedNode f i T)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact (tendsto_finsetSum Finset.univ (fun i _ => node i)).congr fun n =>
      (average_identity hn ho β q ht (Z _) (g _ q) (mg _) (rep _)).symm
  have agree (L : ℕ) (hL : 0<L) (z : Sample L) :
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), F L (z,t)=R L (z,t)-A L (z,t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,ae_restrict_of_ae (rep L z)] with t hh ht'
    exact pointwise hL β q z _ t _ (ht' hh.1).1
  have e : Tendsto (fun L : ℕ => w L*(single y (Z L) (g L) q T-(integrate y T (R L)-k*integrate y T (S L))))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ eg
    filter_upwards [rad.1,typical_budget y,eventually_gt_atTop (0:ℕ)] with L ri b hL
    have ix := ReLUPhysicalPrefix.integrability hn ho hL (P L) q (mg L) (rep L) b.1 b.2 T
    have db := ix.1.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono
      (Ioc_subset_Ioi_self : Ioc (0:ℝ) T ⊆ _) le_rfl))
    have fi : Integrable (F L) (onWindow y T) := by simpa using db.sub ix.2
    have si : Integrable (S L) (onWindow y T) := average_integrable hn ho β q ht (Z L) (g L q) (mg L) (rep L)
    have x := comparison y T (F L) (R L) (A L) (fun p => k*S L p) fi ri (si.const_mul k) (agree L hL)
    have eq : integrate y T (fun p => k*S L p)=k*integrate y T (S L) := by simp only [integrate,integral_const_mul]
    rw [eq] at x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left x (sqrt_nonneg _)
  have total := e.add (rad.2.sub (cS.const_mul k))
  simp only [zero_sub,zero_add] at total
  have res := (total.congr (fun L => show
    w L*(single y (Z L) (g L) q T-(integrate y T (R L)-k*integrate y T (S L)))+
      (w L*integrate y T (R L)-k*(w L*integrate y T (S L))) = w L*single y (Z L) (g L) q T by ring))
  have rt : τ=1/2 ∨ τ=2 := by cases q <;> norm_num [τ,SmoothBias.rate]
  obtain ⟨ha,hb⟩ := ReLUMixedCanonical.rates_pos hn ho rt
  have v := mark_sum_eq_singlePrefix (SmoothBias.rate_pos q) f ha hb ht
  have neq : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  have eq : -(k*∑ i,markedNode f i T) = -singlePrefix f T/(N:ℝ)^2 := by
    rw [←v];dsimp only [k,weight,τ];field_simp
  rw [←eq]
  exact res

end CircleFiniteWidth.ReLUOneRatePrefix
