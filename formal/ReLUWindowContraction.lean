module
public import ReLUPhysicalPrefix
public import ReLURadialMean
import all ReLUPhysicalPrefix
import all ReLURadialMean
import all ReLUPopulationReplacement
import all ReLUDriftReduction
import all ReLUTargetModes
import all CircleGridSpectrum
import all CircleTangentDrift
import all NGridIdentification
import Mathlib.Tactic

/-! The population projection contributes a negative constant-mode Gram row.
The true moving angular population row disappears after integration against
the deterministic target residual at the physical square-root normalization. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory CircleFlowPath CircleTangentDrift CircleFiniteMesh
open scoped Topology
namespace CircleFiniteWidth.ReLUWindowContraction
open ReLUExperiment ReLUTargetModes ReLUPhysicalPrefix ReLUProjectedDrift ReLUPopulationReplacement
open ReLURadialMean ReLUUniformTracking ReLUMirroredLocalization ReLULocalization ReLUTubeMeasure

def weight (N : ℕ) (τ : ℝ) := (2+τ)/(π*π*rate0 N τ)

theorem weight_actual (n : ℕ) (hn : 3≤n+1) (ho : Odd (n+1)) (q : Bool) :
    CircleSpectrum.weight (SmoothBias.rate q) n=weight (n+1) (SmoothBias.rate q) := by
  let τ := SmoothBias.rate q
  have lo : 0≤τ := (SmoothBias.rate_pos q).le
  have hi : τ≤2 := by cases q <;> norm_num [τ,SmoothBias.rate]
  rw [CircleGridSpectrum.weight_from_grid_alias n hn ho τ lo hi,weight,rate0_alias (Nat.succ_pos _) lo hi]
  simp only [CircleKappaSpectrumLimit.aliasRate,Int.cast_zero,CircleSpectrum.k0]
  ring

def rowCoordinate {N L : ℕ} (β : ℝ) (q : Bool) (z : Sample L) (v : State (L+L)) (t : ℝ) (u : Fin N) :=
  total (SmoothBias.rate q) (circleInput N u) z v * raw N (SmoothBias.rate q) β t u

def gramTerm {N L : ℕ} [NeZero N] (β : ℝ) (q : Bool) (z : Sample L) (v : State (L+L))
    (t : ℝ) (g : Fin N → Fin (L+L) → ℝ) :=
  let τ := SmoothBias.rate q
  populationProjection N q ((gramOp (gridGram τ v g)-initialOp (N:=N) τ (initial z))
    (rmsCoordinates (raw N τ β t)))

theorem pointwise {N L : ℕ} [NeZero N] (hL : 0<L) (β : ℝ) (q : Bool) (z : Sample L)
    (v : State (L+L)) (t : ℝ) (g : Fin N → Fin (L+L) → ℝ) (ag : gridGates v g) :
    populationDefect (target N β) q (initial z) v t g =
      (∑ u : Fin N, rowCoordinate β q z v t u)/(N:ℝ) - gramTerm β q z v t g := by
  simp only [populationDefect,reference_eq,sub_apply,initialRow,rowOp_rms,gramTerm]
  rw [←sub_div,←Finset.sum_sub_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro u _
  rw [←sub_mul,total_eq hL _ _ _ _ ag]
  rfl

private theorem weighted_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {T : ℝ}
    {F : Ω × ℝ → ℝ} (iF : Integrable F (μ.prod (volume.restrict (Ioc 0 T))))
    (w : ℝ → ℝ) (mw : Continuous w) :
    Integrable (fun p : Ω × ℝ => F p*w p.2) (μ.prod (volume.restrict (Ioc 0 T))) := by
  obtain ⟨B,b⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 T) mw.continuousOn
  apply (iF.norm.mul_const B).mono' (iF.aestronglyMeasurable.mul (mw.measurable.comp measurable_snd).aestronglyMeasurable)
  have h := (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=volume.restrict (Ioc 0 T))).tendsto_ae.eventually
    (ae_restrict_mem (μ:=volume) measurableSet_Ioc)
  filter_upwards [h] with p hp
  change ‖F p*w p.2‖≤_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (b _ ⟨hp.1.le,hp.2⟩) (norm_nonneg _)

private theorem test_zero {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (μ : (L : ℕ) → Measure (Ω L))
    [∀ L, SFinite (μ L)] {T : ℝ} (ht : 0≤T) (F : (L : ℕ) → Ω L × ℝ → ℝ)
    (hI : ∀ᶠ L in atTop, Integrable (F L) ((μ L).prod (volume.restrict (Ioc 0 T))))
    (cap : ∀ δ : ℝ, 0<δ → ∀ᶠ L in atTop, ∀ t∈Icc 0 T,
      ∫ z,|F L (z,t)| ∂μ L ≤ δ*physicalScale L)
    (w : ℝ → ℝ) (mw : Continuous w) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))* ∫ z, ∫ t in Ioc 0 T, F L (z,t)*w t ∂volume ∂μ L) atTop (𝓝 0) := by
  obtain ⟨B,b⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 T) mw.continuousOn
  let D := 1+|B|+|T|
  have hD : 0<D := by dsimp [D];positivity
  have bt : B≤D := by dsimp [D];linarith [le_abs_self B,abs_nonneg T]
  have tt : T≤D := by dsimp [D];linarith [le_abs_self T,abs_nonneg B]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/(2*D^2)
  have hδ : 0<δ := by dsimp [δ];positivity
  filter_upwards [hI,cap δ hδ,eventually_gt_atTop (0:ℕ)] with L iF bd hL
  have sc : 0<physicalScale L := by unfold physicalScale;positivity
  let W := sqrt (2*(L:ℝ))
  have hW : 0<W := by dsimp [W];positivity
  have wi := weighted_integrable (μ L) iF w mw
  have eq := integral_integral_swap (f:=fun z t => F L (z,t)*w t) wi
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (sqrt_nonneg _),eq]
  have bound : |∫ t in Ioc 0 T, ∫ z,F L (z,t)*w t ∂μ L| ≤ T*(δ*physicalScale L*D) := by
    apply abs_integral_le_integral_abs.trans
    have goal' := integral_mono_of_nonneg (μ:=volume.restrict (Ioc 0 T))
      (ae_of_all _ (fun t => abs_nonneg (∫ z,F L (z,t)*w t ∂μ L))) (integrable_const (δ*physicalScale L*D))
      (by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hh
        have hm : t∈Icc 0 T := ⟨hh.1.le,hh.2⟩
        rw [integral_mul_const,abs_mul]
        exact mul_le_mul (abs_integral_le_integral_abs.trans (bd t hm)) ((b t hm).trans bt)
          (abs_nonneg _) (mul_nonneg hδ.le sc.le))
    simpa [Real.volume_real_Ioc_of_le ht] using goal'
  apply (mul_le_mul_of_nonneg_left bound hW.le).trans_lt
  change W*(T*(δ*W⁻¹*D))<ε
  calc W*(T*(δ*W⁻¹*D)) = T*(δ*D) := by field_simp
       _ ≤ D*(δ*D) := mul_le_mul_of_nonneg_right tt (mul_nonneg hδ.le hD.le)
       _ = ε/2 := by dsimp only [δ];field_simp
       _ < ε := half_lt_self he

abbrev onWindow {N L : ℕ} [NeZero N] (y : Fin N → ℝ) (T : ℝ) :=
  ((law L).restrict (typicalSet y L)).prod (volume.restrict (Ioc 0 T))

def radial {N L : ℕ} (β : ℝ) (q : Bool) (Z : Trajectories L) (p : Sample L × ℝ) :=
  (∑ u : Fin N, rowCoordinate β q p.1 (Z q p.1 p.2) p.2 u)/(N:ℝ)

def integrate {N L : ℕ} [NeZero N] (y : Fin N → ℝ) (T : ℝ) (f : Sample L × ℝ → ℝ) :=
  ∫ z in typicalSet y L, ∫ t in Ioc 0 T,f (z,t) ∂volume ∂law L

theorem radial_window {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (β : ℝ) (q : Bool) (T : ℝ) (ht : 0≤T)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L, Physical (target N β) (Z L)) :
    (∀ᶠ L in atTop, Integrable (radial (N:=N) β q (Z L)) (onWindow (target N β) T)) ∧
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*integrate (target N β) T (radial (N:=N) β q (Z L))) atTop (𝓝 0) := by
  let y := target N β
  let F := fun L (u : Fin N) (p : Sample L × ℝ) => total (SmoothBias.rate q) (circleInput N u) p.1 (Z L q p.1 p.2)
  let W := fun (u : Fin N) (t : ℝ) => raw N (SmoothBias.rate q) β t u
  let E := fun L (u : Fin N) (p : Sample L × ℝ) => F L u p*W u p.2
  have w (u : Fin N) : Continuous (W u) := by unfold W raw CircleKappa.decay;fun_prop
  have each (u : Fin N) : ∀ᶠ L in atTop, Integrable (F L u) (onWindow y T) :=
    (joint_integrable hn ho β q T ht u).mono (fun L h => h (Z L) (P L))
  have weighted := (eventually_all.mpr (fun u : Fin N => (each u).mono (fun L h =>
    weighted_integrable ((law L).restrict (typicalSet y L)) h (W u) (w u))))
  have ri : ∀ᶠ L in atTop, Integrable (radial (N:=N) β q (Z L)) (onWindow y T) :=
    weighted.mono (fun _ hi => (integrable_finsetSum _ (fun j _ => hi j)).div_const _)
  refine ⟨ri,?_⟩
  have one (u : Fin N) : Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*integrate y T (E L u)) atTop (𝓝 0) :=
    test_zero (fun L => (law L).restrict (typicalSet y L)) ht (fun L => F L u) (each u)
      (fun δ hd => (row_uniform hn ho β q T ht u δ hd).mono (fun L h => h (Z L) (P L))) (W u) (w u)
  have sum := (tendsto_finsetSum Finset.univ (fun u _ => one u)).div_const (N:ℝ)
  simp only [Finset.sum_const_zero,zero_div] at sum
  apply sum.congr'
  filter_upwards [weighted,ri] with L hi hri
  have h (u : Fin N) : integrate y T (E L u)=∫ p,E L u p ∂onWindow y T := (integral_prod _ (hi u)).symm
  simp only [h]
  rw [show integrate y T (radial (N:=N) β q (Z L))=∫ p,radial (N:=N) β q (Z L) p ∂onWindow y T
    from (integral_prod _ hri).symm]
  change _ = _*((∫ p,(∑ u,E L u p)/(N:ℝ) ∂onWindow y T))
  rw [integral_div,integral_finsetSum _ (fun u _ => hi u),←Finset.mul_sum,←mul_div_assoc]

/-- The finite-window signed comparison only requires equality of the moving
decomposition for almost every time separately at each physical seed. -/
theorem comparison {N L : ℕ} [NeZero N] (y : Fin N → ℝ) (T : ℝ) (f r a s : Sample L × ℝ → ℝ)
    (fi : Integrable f (onWindow y T)) (ri : Integrable r (onWindow y T)) (si : Integrable s (onWindow y T))
    (agree : ∀ z, ∀ᵐ t ∂volume.restrict (Ioc 0 T), f (z,t)=r (z,t)-a (z,t)) :
    |integrate y T f-(integrate y T r-integrate y T s)| ≤ integrate y T (fun p => |a p-s p|) := by
  let d := fun p => f p-r p+s p
  have di : Integrable d (onWindow y T) := (fi.sub ri).add si
  have h : integrate y T f-(integrate y T r-integrate y T s)=∫ p,d p ∂onWindow y T := by
    unfold integrate d
    rw [←integral_prod _ fi,←integral_prod _ ri,←integral_prod _ si]
    change _=∫ p,(f-r) p+s p ∂onWindow y T
    rw [integral_add (fi.sub ri) si]
    change _=(∫ p,f p-r p ∂onWindow y T)+_
    rw [integral_sub fi ri]
    ring
  rw [h]
  apply abs_integral_le_integral_abs.trans_eq
  rw [integral_prod _ di.abs]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  apply integral_congr_ae
  filter_upwards [agree z] with t ht
  change |f (z,t)-r (z,t)+s (z,t)|=_
  rw [ht]
  rw [show r (z,t)-a (z,t)-r (z,t)+s (z,t) = -(a (z,t)-s (z,t)) by ring,abs_neg]

end CircleFiniteWidth.ReLUWindowContraction
