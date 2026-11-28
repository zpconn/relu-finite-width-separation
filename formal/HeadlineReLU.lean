module
public import ReLUHeadlinePrefix
public import ReLUEndpointAssembly
public import SmoothPopulationSlope
import all ReLUHeadlinePrefix
import Mathlib.Tactic

/-! Fixed odd-grid targets, measured endpoint shortfall, and the deterministic
passage from arbitrary finite time cutoffs to the signed endpoint coefficient. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace CircleFiniteWidth.HeadlineReLU
open ReLUTargetModes ReLUHeadlinePrefix ReLUExperiment

/-- The actual Gaussian shared-seed experiment at the literal interpolation endpoint.
Each positive integer L counts one half of a network of physical width 2L. -/
def endpointLaw (N : ℕ) (mixed : Bool) : Prop :=
  ∀ Z : (L : ℕ) → Trajectories L, (∀ L, Physical (labels N mixed) (Z L)) →
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*shortfall (labels N mixed) (Z L)) atTop (𝓝 (coefficient N mixed))

theorem targets_have_mean_one {N : ℕ} (hn : 3≤N) (m : Bool) : (∑ i,labels N m i)/(N:ℝ)=1 :=
  target_mean hn _

theorem exists_experiment (N : ℕ) (m : Bool) :
    ∃ Z : (L : ℕ) → Trajectories L, ∀ L, Physical (labels N m) (Z L) := by
  choose z hz using (fun L : ℕ => exists_physical (L:=L) (labels N m))
  exact ⟨z,hz⟩

theorem positive {N : ℕ} (hn : 3≤N) (ho : Odd N) (mixed : Bool) : 0<coefficient N mixed := by
  cases mixed with
  | false => exact CircleConstKappa.paired_pos hn ho
  | true => exact ReLUMixedCanonical.positive hn ho

/-- Along odd grid sizes, the ratio has its positive integral limit for the mixed
target, while the ratio for the constant target converges to zero. -/
theorem large_grid :
    (∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop, Odd N →
        |coefficient N true/N-CircleKappa.continuumPaired|<ε) ∧
      (0.53930430860<CircleKappa.continuumPaired ∧ CircleKappa.continuumPaired<0.53930430862) ∧
      Tendsto (fun N : ℕ => coefficient N false/N) atTop (𝓝 0) :=
  ⟨ReLUMixedCanonical.normalized_limit,CircleKappa.continuumPaired_enclosure,CircleConstKappa.normalized_limit⟩

/-- The same population comparison applies to both target labels. -/
def populationReference (N : ℕ) [NeZero N] := SmoothBias.paired N
  (fun q => SmoothPopulationSlope.populationSlope N .frozen (SmoothBias.rate q) none)

theorem shortfall_eq {N L : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed : Bool) (Z : Trajectories L) :
    shortfall (labels N mixed) Z=populationReference N-slope N Z := by
  unfold shortfall SmoothBias.reference populationReference
  congr 2
  funext q
  exact SmoothPopulationSlope.frozen_mean_one_slope hn ho SmoothBias.rate SmoothBias.rate_pos _ (targets_have_mean_one hn mixed) q none

/-- Filter formulation of the mixed-target ratio along the odd integers. -/
theorem odd_ratio_tendsto :
    Tendsto (fun N : ℕ => coefficient N true/N) (atTop ⊓ 𝓟 {N | Odd N}) (𝓝 CircleKappa.continuumPaired) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  rw [eventually_inf_principal]
  simpa only [Real.dist_eq,coefficient,ite_true,Set.mem_ofPred_eq] using ReLUMixedCanonical.normalized_limit ε he

theorem copy_pair_limit {N : ℕ} (hn : 3≤N) (ho : Odd N) (mixed : Bool) (T : ℝ)
    (Y : Bool → ℕ → ℝ)
    (fast : Tendsto (Y true) atTop (𝓝 (-singlePrefix (mesh hn ho mixed (.inr (rfl : (2:ℝ)=2))) T/(N:ℝ)^2)))
    (slow : Tendsto (Y false) atTop (𝓝 (-singlePrefix (mesh hn ho mixed (.inl (rfl : (1/2:ℝ)=1/2))) T/(N:ℝ)^2))) :
    Tendsto (fun L => SmoothBias.paired N (fun q => Y q L)) atTop (𝓝 (pairedPrefix hn ho mixed T)) := by
  have h := (slow.sub fast).const_mul ((N:ℝ)^2)
  convert h using 2
  · rfl
  unfold pairedPrefix
  field_simp [show (N:ℝ)≠0 by exact_mod_cast (show N≠0 by omega)]
  ring

/-- For a uniform endpoint-tail envelope, first take width to infinity with
the training cutoff held fixed, then send that cutoff to infinity. -/
theorem two_limits {X : ℕ → ℝ} {Y : ℝ → ℕ → ℝ} {F : ℝ → ℝ} {k C c : ℝ}
    (hc : 0<c) (pref : ∀ T : ℝ, 0≤T → Tendsto (Y T) atTop (𝓝 (F T)))
    (tail : ∀ T : ℝ, 0≤T → ∀ δ : ℝ, 0<δ → ∀ᶠ L : ℕ in atTop, |X L-Y T L|≤C*exp (-c*T)+δ)
    (limit : Tendsto F atTop (𝓝 k)) : Tendsto X atTop (𝓝 k) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have q : 0<ε/4 := by positivity
  have e : Tendsto (fun T : ℝ => C*exp (-c*T)) atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos hc).2 tendsto_id)).const_mul C
    simpa only [Function.comp_def,id_eq,neg_mul,mul_zero] using h
  obtain ⟨T,ht,ha,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and ((e.eventually_lt_const q).and
    (Metric.tendsto_nhds.mp limit _ q))).exists
  filter_upwards [tail T ht (ε/4) q,Metric.tendsto_nhds.mp (pref T ht) _ q] with L hy hl
  rw [Real.dist_eq] at hb hl ⊢
  linarith [abs_sub_le (X L) (Y T L) k,abs_sub_le (Y T L) (F T) k]

end CircleFiniteWidth.HeadlineReLU
