module
public import ReLUClarkeExperiment
public import ReLUPopulationConstants
public import ReLUPhysicalPrefix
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

/-- The actual Gaussian shared-seed experiment at the infinite-time endpoint.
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

/-- The explicit signed population baseline uses the actual angular Gaussian
zero mode and its discrete training rate. -/
theorem populationReference_eq (N : ℕ) [NeZero N] :
    populationReference N=(N:ℝ)^2*(CircleSpectrum.k0 (1/2)/CircleFiniteMesh.rate0 N (1/2)-
      CircleSpectrum.k0 2/CircleFiniteMesh.rate0 N 2) := by
  unfold populationReference SmoothBias.paired
  change _*(SmoothPopulationSlope.populationSlope N .frozen (1/2) none-
    SmoothPopulationSlope.populationSlope N .frozen 2 none)=_
  rw [ReLUPopulationConstants.slope (by norm_num : (0:ℝ)≤1/2) (by norm_num),
      ReLUPopulationConstants.slope (by norm_num : (0:ℝ)≤2) (by norm_num)]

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

theorem allowed_rate (q : Bool) : SmoothBias.rate q=1/2 ∨ SmoothBias.rate q=2 := by cases q <;> simp [SmoothBias.rate]

/-- Cutoff reduction for a given physical experiment. The analytical input describes
one rate on a bounded time interval with a prescribed measurable representative. -/
theorem endpoint_from_windows {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed : Bool)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L, Physical (labels N mixed) (Z L))
    (g : (L : ℕ) → ReLUProjectedDrift.GateFamily N L)
    (mg : ∀ L q, Measurable (Function.uncurry (g L q)))
    (rep : ∀ L q z, ReLUProjectedDrift.Represents (labels N mixed) (SmoothBias.rate q) (Z L q z) (g L q z))
    (finite : ∀ q T, 0≤T → Tendsto
      (fun L : ℕ => sqrt (2*(L:ℝ))*ReLUPhysicalPrefix.single (labels N mixed) (Z L) (g L) q T)
      atTop (𝓝 (-singlePrefix (mesh hn ho mixed (allowed_rate q)) T/(N:ℝ)^2))) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*shortfall (labels N mixed) (Z L))
      atTop (𝓝 (coefficient N mixed)) := by
  obtain ⟨C,_,tail⟩ := ReLUPhysicalPrefix.endpoint_prefix hn ho (labels N mixed) Z P g mg rep
  apply two_limits (ReLUMirroredLocalization.contraction_pos (NeZero.pos N)) _ tail (prefix_tendsto hn ho mixed)
  intro T hT
  exact copy_pair_limit hn ho mixed T _ (finite true T hT) (finite false T hT)

/-- Distinct deterministic coefficients for the cosine and constant populations. -/
def kappaMirMixed := ReLUMixedCanonical.kappaMixed
def kappaMirConst := CircleConstKappa.paired

theorem labels_mixed (N : ℕ) (i : Fin N) : labels N true i=1+cos (CircleFiniteMesh.angle N i) := by simp [labels,amplitude,target]
theorem labels_constant (N : ℕ) (i : Fin N) : labels N false i=1 := by simp [labels,amplitude,target]

/-- The square-root-width law for the literal population-minus-Gaussian-slope
shortfall, allowing every measurable global Clarke trajectory selection. -/
def clarkeEndpointLaw (N : ℕ) [NeZero N] (y : Fin N→ℝ) (κ : ℝ) : Prop :=
  ∀ Z : (L : ℕ) → Trajectories L, (∀ L,ReLUClarkeExperiment.Selection y (Z L)) →
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*(populationReference N-slope N (Z L))) atTop (𝓝 κ)

theorem clarke_of_physical {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed : Bool)
    (h : endpointLaw N mixed) : clarkeEndpointLaw N (labels N mixed) (coefficient N mixed) := by
  intro Z g
  simpa only [←shortfall_eq hn ho mixed] using h Z (fun L => (g L).physical)

/-- The inverse-width-scaled signed bias diverges at every grid where its
root-width limit is strictly positive. -/
theorem inverse_width_diverges {N : ℕ} [NeZero N] {y : Fin N→ℝ} {κ : ℝ}
    (hk : 0<κ) (h : clarkeEndpointLaw N y κ)
    {Z : (L : ℕ) → Trajectories L} (sel : ∀ L,ReLUClarkeExperiment.Selection y (Z L)) :
    Tendsto (fun L : ℕ => (2*(L:ℝ))*(populationReference N-slope N (Z L))) atTop atTop := by
  have lower := (h Z sel).eventually_const_lt (show κ/2<κ by linarith)
  have divg := ReLUMirroredLocalization.widthRoot_infty.atTop_mul_const (show 0<κ/2 by positivity)
  apply tendsto_atTop_mono' _ _ divg
  filter_upwards [lower] with L hL
  have nn : 0≤2*(L:ℝ) := by positivity
  calc ReLUMirroredLocalization.widthRoot L*(κ/2)
      ≤ sqrt (2*(L:ℝ))*(sqrt (2*(L:ℝ))*(populationReference N-slope N (Z L))) :=
        by simpa only [ReLUMirroredLocalization.widthRoot,Nat.cast_add,two_mul] using
          (mul_le_mul_of_nonneg_left hL.le (sqrt_nonneg (2*(L:ℝ))))
    _ = _ := by rw [←mul_assoc,mul_self_sqrt nn]

/-- Every constant-target oriented path has pure sliding at almost every
positive observation time. The fractional squared gate survives with an
explicit strictly negative second moment. -/
theorem pure_sliding {N : ℕ} (hn : 3≤N) (ho : Odd N) (q : Bool)
    (f : CircleConstKappa.Mesh N (SmoothBias.rate q)) (i : Fin N) (d : Bool) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      CircleKappaGate.D 1 ((f i d).gp t) ((f i d).gm t)=0 ∧
      CircleKappaGate.D 2 ((f i d).gp t) ((f i d).gm t)=
        -CircleKink.constantClock N (CircleFiniteMesh.rate0 N (SmoothBias.rate q)) t/4 ∧
      CircleKappaGate.D 2 ((f i d).gp t) ((f i d).gm t)<0 :=
  CircleConstKappa.path_defects (by exact_mod_cast (show 0<N by omega))
    (ReLUMixedCanonical.rates_pos hn ho (allowed_rate q)).1 (f i d)

theorem coefficient_limits :
    (∀ N : ℕ, 3≤N → Odd N → 0<kappaMirMixed N ∧ 0<kappaMirConst N) ∧
    Tendsto (fun N : ℕ => kappaMirMixed N/N) (atTop ⊓ 𝓟 {N | Odd N}) (𝓝 CircleKappa.continuumPaired) ∧
    (0.53930430860<CircleKappa.continuumPaired ∧ CircleKappa.continuumPaired<0.53930430862) ∧
    Tendsto (fun N : ℕ => kappaMirConst N/N) atTop (𝓝 0) ∧
    Tendsto kappaMirConst atTop (𝓝 (21*π^3/800)) ∧
    (0.81391476285786<21*π^3/800 ∧ 21*π^3/800<0.81391476285788) :=
  ⟨fun _ hn ho => ⟨ReLUMixedCanonical.positive hn ho,CircleConstKappa.paired_pos hn ho⟩,
    odd_ratio_tendsto,CircleKappa.continuumPaired_enclosure,CircleConstKappa.normalized_limit,
    CircleConstKappa.paired_limit,CircleConstKappa.enclosure⟩

/-- The two endpoint laws on odd grids, the different large-grid limits,
and the gate-moment witness for pure sliding on the constant target. -/
structure CoupledLaw : Prop where
  mixed : ∀ (N : ℕ) [NeZero N], 3≤N → Odd N →
    clarkeEndpointLaw N (fun i => 1+cos (CircleFiniteMesh.angle N i)) (kappaMirMixed N)
  constant : ∀ (N : ℕ) [NeZero N], 3≤N → Odd N →
    clarkeEndpointLaw N (fun _ => 1) (kappaMirConst N)
  positive : ∀ N : ℕ, 3≤N → Odd N → 0<kappaMirMixed N ∧ 0<kappaMirConst N
  mixed_ratio : Tendsto (fun N : ℕ => kappaMirMixed N/N) (atTop ⊓ 𝓟 {N | Odd N}) (𝓝 CircleKappa.continuumPaired)
  enclosure : 0.53930430860<CircleKappa.continuumPaired ∧ CircleKappa.continuumPaired<0.53930430862
  constant_ratio : Tendsto (fun N : ℕ => kappaMirConst N/N) atTop (𝓝 0)
  constant_limit : Tendsto kappaMirConst atTop (𝓝 (21*π^3/800))
  constant_enclosure : 0.81391476285786<21*π^3/800 ∧ 21*π^3/800<0.81391476285788
  sliding : ∀ (N : ℕ), 3≤N → Odd N → ∀ (q : Bool) (f : CircleConstKappa.Mesh N (SmoothBias.rate q))
    (i : Fin N) (d : Bool), ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      CircleKappaGate.D 1 ((f i d).gp t) ((f i d).gm t)=0 ∧
      CircleKappaGate.D 2 ((f i d).gp t) ((f i d).gm t)<0

/-- The bounded-time quantity that is passed from the physical face analysis
to the global endpoint theorem. -/
def physicalWindowLaw {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed : Bool) : Prop :=
  ∀ (Z : (L : ℕ) → Trajectories L), (∀ L,Physical (labels N mixed) (Z L)) →
    ∀ g : (L : ℕ) → ReLUProjectedDrift.GateFamily N L,
    (∀ L q,Measurable (Function.uncurry (g L q))) →
    (∀ L q z,ReLUProjectedDrift.Represents (labels N mixed) (SmoothBias.rate q) (Z L q z) (g L q z)) →
    ∀ q T, 0≤T → Tendsto
      (fun L : ℕ => sqrt (2*(L:ℝ))*ReLUPhysicalPrefix.single (labels N mixed) (Z L) (g L) q T)
      atTop (𝓝 (-singlePrefix (mesh hn ho mixed (allowed_rate q)) T/(N:ℝ)^2))

theorem endpoint_of_windows {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed : Bool)
    (windows : physicalWindowLaw hn ho mixed) : endpointLaw N mixed := by
  intro Z phys
  choose g mg rep using fun L => ReLUProjectedDrift.borel_physical_gates (phys L)
  exact endpoint_from_windows hn ho mixed Z phys g mg rep (windows Z phys g mg rep)

theorem assemble (windows : ∀ {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (mixed : Bool),
    physicalWindowLaw hn ho mixed) : CoupledLaw := by
  obtain ⟨pos,lim,encl,ratio,cLim,cEncl⟩ := coefficient_limits
  refine ⟨?_,?_,pos,lim,encl,ratio,cLim,cEncl,?_⟩
  · intro N _ hn ho
    rw [←funext (labels_mixed N)]
    exact clarke_of_physical hn ho true (endpoint_of_windows hn ho true (windows hn ho true))
  · intro N _ hn ho
    rw [←funext (labels_constant N)]
    exact clarke_of_physical hn ho false (endpoint_of_windows hn ho false (windows hn ho false))
  · intro N hn ho q f i d
    filter_upwards [pure_sliding hn ho q f i d] with t h
    exact ⟨h.1,h.2.2⟩

end CircleFiniteWidth.HeadlineReLU
