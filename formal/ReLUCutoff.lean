module
public import ReLURadialMajorant
public import ReLUPhysicalMarks
import all ReLURadialMajorant
import all ReLUTubeMeasure
import all SmoothStaticTaylor
import all SmoothCoercivity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Removing noncompact and degenerate readouts and tangential coordinates
after dividing a physical face contribution by its small tube width. -/
public section
noncomputable section
open scoped Classical
open Filter MeasureTheory ProbabilityTheory Set Real MirrorParity
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.ReLUTubeMeasure
open CircleFiniteWidth.ReLUTubeProbability
namespace CircleFiniteWidth.ReLUCutoff

def markWeight (p : ℝ × ℝ) := 1+|p.1|+|p.2|

/-- Both nonzero absolute mark coordinates lie between 1/M and M. -/
def regular (M : ℕ) : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ |p.1| ≤ M ∧ |p.2| ≤ M ∧
  |p.1|⁻¹ ≤ M ∧ |p.2|⁻¹ ≤ M}

theorem regular_measurable (M : ℕ) : MeasurableSet (regular M) := by
  unfold regular
  apply MeasurableSet.inter ((measurableSet_singleton (0:ℝ)).preimage measurable_fst).compl
  apply MeasurableSet.inter ((measurableSet_singleton (0:ℝ)).preimage measurable_snd).compl
  exact (measurableSet_le measurable_fst.abs measurable_const).inter
    ((measurableSet_le measurable_snd.abs measurable_const).inter
    ((measurableSet_le measurable_fst.abs.inv measurable_const).inter (measurableSet_le measurable_snd.abs.inv measurable_const)))

private theorem eventual_regular : ∀ᵐ p ∂markLaw, ∀ᶠ n : ℕ in atTop, p ∈ regular n := by
  have := nullSingletonClass_gaussianReal (μ:=0) (by norm_num : (1:NNReal) ≠ 0)
  have h0 : ∀ᵐ a ∂normal, a ≠ 0 := by rw [ae_iff]; simp
  have ha : ∀ᵐ p ∂markLaw, p.1 ≠ 0 := measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually h0
  have ht : ∀ᵐ p ∂markLaw, p.2 ≠ 0 := measurePreserving_snd.quasiMeasurePreserving.tendsto_ae.eventually h0
  filter_upwards [ha,ht] with p h₁ h₂
  have b (x : ℝ) : ∀ᶠ n : ℕ in atTop, x  ≤  (n:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [b |p.1|,b |p.2|,b |p.1|⁻¹,b |p.2|⁻¹] with n h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

@[simp] private theorem weight_abs (p : ℝ × ℝ) : |markWeight p| = markWeight p :=
  abs_of_nonneg (by unfold markWeight; positivity)

theorem markWeight_moment (k : ℕ) : Integrable (fun p => markWeight p^k) markLaw := by
  have idm := memLp_id_gaussianReal' (μ:=0) (v:=1) (k:ENNReal) (by simp)
  have m₁ : MemLp (fun p : ℝ × ℝ => |p.1|) k markLaw := idm.norm.comp_measurePreserving measurePreserving_fst
  have m₂ : MemLp (fun p : ℝ × ℝ => |p.2|) k markLaw := idm.norm.comp_measurePreserving measurePreserving_snd
  have m : MemLp markWeight k markLaw := ((memLp_const (1:ℝ)).add m₁).add m₂
  simpa only [Real.norm_eq_abs,weight_abs]
    using m.integrable_norm_pow'

def cutoffCost (M k : ℕ) := ∫ p in (regular M)ᶜ, markWeight p^k ∂markLaw

theorem cutoffCost_zero (k : ℕ) : Tendsto (fun n => cutoffCost n k) atTop (nhds 0) := by
  have meas (n : ℕ) : AEStronglyMeasurable ((regular n)ᶜ.indicator (fun p => markWeight p^k)) markLaw :=
    ((show Measurable (fun p => markWeight p^k) by unfold markWeight; fun_prop).indicator (regular_measurable n).compl).aestronglyMeasurable
  have lim := tendsto_integral_of_dominated_convergence (fun p => markWeight p^k) meas (markWeight_moment k)
    (fun n => ae_of_all _ (fun p => by
      by_cases hp : p∈regular n
      · simp [hp]; unfold markWeight; positivity
      · simp [hp]))
    (f:=fun _ => (0:ℝ)) (by
      filter_upwards [eventual_regular] with p hp
      apply tendsto_const_nhds.congr'
      filter_upwards [hp] with n hn
      simp [hn])
  simpa only [integral_indicator (regular_measurable _).compl,integral_zero,cutoffCost] using lim

private theorem gaussian_band {t : ℝ} (ht : 0 ≤ t) :
    normal.real (Icc (-t) t)  ≤  2*t := by
  have b : normal.real (Icc (-t) t) ≤ volume.real (Icc (-t) t) :=
    ENNReal.toReal_mono (by simp) (normal_le_volume _)
  rw [Real.volume_real_Icc_of_le (by linarith : -t  ≤  t)] at b
  linarith

/-- An integrable cylinder dominating all physical discarded tube weights. -/
def cylinder (M k : ℕ) (e C : ℝ) (p : Marks) :=
  if p.1 ∉ regular M ∧ |p.2|  ≤  2*C*e*markWeight p.1 then (2*markWeight p.1)^k else 0

private theorem cylinder_integrable (M k : ℕ) (e C : ℝ) :
    Integrable (cylinder M k e C) (markLaw.prod normal) := by
  have meas : Measurable (cylinder M k e C) := by
    unfold cylinder
    apply Measurable.ite (((regular_measurable M).compl.preimage measurable_fst).inter ?_)
    · unfold markWeight; fun_prop
    · exact measurable_const
    · exact measurableSet_le measurable_snd.abs (show Measurable (fun x : Marks => 2*C*e*markWeight x.1) by unfold markWeight; fun_prop)
  apply (((markWeight_moment k).const_mul ((2:ℝ)^k)).comp_fst normal).mono' meas.aestronglyMeasurable
  filter_upwards with p
  unfold cylinder
  split_ifs <;> simp [mul_pow,markWeight,abs_of_nonneg (by positivity : 0  ≤  1+|p.1.1|+|p.1.2|)]
  positivity

theorem cylinder_bound (M k : ℕ) {e C : ℝ} (he : 0<e) (hc : 0 ≤ C) :
    (∫ p, cylinder M k e C p ∂markLaw.prod normal)/e  ≤  4*C*2^k*cutoffCost M (k+1) := by
  rw [integral_prod _ (cylinder_integrable M k e C)]
  let f := fun p : ℝ × ℝ => (regular M)ᶜ.indicator (fun p => (4*C*e*2^k)*markWeight p^(k+1)) p
  have fi : Integrable f markLaw := ((markWeight_moment (k+1)).const_mul _).indicator (regular_measurable M).compl
  have bound (p : ℝ × ℝ) : (∫ u, cylinder M k e C (p,u) ∂normal)  ≤  f p := by
    have hw : 0 ≤ markWeight p := by unfold markWeight; positivity
    by_cases hp : p ∈ regular M
    · simp [cylinder,hp,f]
    · let t := 2*C*e*markWeight p
      have ht : 0 ≤ t := by dsimp [t]; positivity
      have eq : (fun u => cylinder M k e C (p,u)) = (Icc (-t) t).indicator (fun _ => (2*markWeight p)^k) := by
        funext u; simp [cylinder,hp,Set.indicator,t,abs_le]
      rw [eq,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
      simp only [f,mem_compl_iff,hp,not_false_eq_true,indicator_of_mem]
      have h := mul_le_mul_of_nonneg_right (gaussian_band ht) (pow_nonneg (by positivity : 0 ≤ 2*markWeight p) k)
      exact h.trans_eq (by dsimp [t]; rw [mul_pow,pow_succ]; ring)
  have h := integral_mono (cylinder_integrable M k e C).integral_prod_left fi bound
  simp only [f,integral_indicator (regular_measurable M).compl,integral_const_mul] at h
  apply (div_le_iff₀ he).mpr
  exact h.trans_eq (by unfold cutoffCost; ring)

theorem chart_size (θ : ℝ) (p : Param) :
    size p  ≤  markWeight (faceChart θ p).1 + |(faceChart θ p).2| := by
  rw [faceChart_coords]
  let a := -sin θ*p.2.1+cos θ*p.2.2
  let b := cos θ*p.2.1+sin θ*p.2.2
  have e : a^2+b^2=p.2.1^2+p.2.2^2 := by
    dsimp [a,b]; linear_combination (p.2.1^2+p.2.2^2)*(sin_sq_add_cos_sq θ)
  have h : hiddenRadius p.2  ≤  |a|+|b| := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b),sq_abs a,sq_abs b]⟩
  change |p.1|+hiddenRadius p.2  ≤  (1+|p.1|+|a|)+|b|
  linarith

def discardedWeight (θ e C : ℝ) (M k : ℕ) (p : Param) :=
  if (faceChart θ p).1 ∉ regular M ∧ |(faceChart θ p).2|  ≤  C*e*size p then size p^k else 0

theorem discarded_le (θ : ℝ) (M k : ℕ) {e C : ℝ} (he : 0<e) (hc : 0 ≤ C) (hsmall : C*e ≤ 1/2) (p : Param) :
    discardedWeight θ e C M k p  ≤  cylinder M k e C (faceChart θ p) := by
  have w := chart_size θ p
  have hw : 0 ≤ markWeight (faceChart θ p).1 := by unfold markWeight; positivity
  have hr : 0 ≤ size p := by unfold size hiddenRadius; positivity
  by_cases H : (faceChart θ p).1 ∉ regular M ∧ |(faceChart θ p).2|  ≤  C*e*size p
  · have sm : size p  ≤  2*markWeight (faceChart θ p).1 := by
      linarith [H.2,mul_le_mul_of_nonneg_right hsmall hr]
    have b : |(faceChart θ p).2|  ≤  2*C*e*markWeight (faceChart θ p).1 :=
      H.2.trans ((mul_le_mul_of_nonneg_left sm (mul_nonneg hc he.le)).trans_eq (by ring))
    simpa [discardedWeight,cylinder,H,And.intro H.1 b] using pow_le_pow_left₀ hr sm k
  · simp [discardedWeight,H,cylinder]; split_ifs <;> positivity

private theorem discarded_meas (θ e C : ℝ) (M k : ℕ) : Measurable (discardedWeight θ e C M k) := by
  have ms : Measurable size := by unfold size hiddenRadius; fun_prop
  have mf := (faceChart θ).measurable
  unfold discardedWeight
  exact (ms.pow_const k).ite (((regular_measurable M).compl.preimage (measurable_fst.comp mf)).inter
    (measurableSet_le ((measurable_snd.comp mf).abs) (ms.const_mul _))) measurable_const

theorem size_nonneg (p : Param) : 0 ≤ size p := by unfold size hiddenRadius; positivity

theorem discarded_nonneg (θ e C : ℝ) (M k : ℕ) (p : Param) : 0 ≤ discardedWeight θ e C M k p := by
  unfold discardedWeight
  split_ifs
  · exact pow_nonneg (size_nonneg p) k
  · exact le_rfl

theorem discarded_integrable (θ : ℝ) (M k : ℕ) {e C : ℝ} (he : 0<e) (hc : 0≤C) (hsmall : C*e≤1/2) :
    Integrable (discardedWeight θ e C M k) gaussianParam := by
  apply ((faceChart_law θ).integrable_comp_of_integrable (cylinder_integrable M k e C)).mono'
    (discarded_meas θ e C M k).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (discarded_nonneg θ e C M k p)]
  exact discarded_le θ M k he hc hsmall p

/-- Uniform in the small tube width; the right side tends to zero with M. -/
theorem marked_cutoff (θ : ℝ) (M k : ℕ) {e C : ℝ} (he : 0<e) (hc : 0 ≤ C) (hsmall : C*e ≤ 1/2) :
    (∫ p, discardedWeight θ e C M k p ∂gaussianParam)/e  ≤  4*C*2^k*cutoffCost M (k+1) := by
  have hi := (faceChart_law θ).integrable_comp_of_integrable (cylinder_integrable M k e C)
  have di := discarded_integrable θ M k he hc hsmall
  have b := integral_mono di hi (discarded_le θ M k he hc hsmall)
  change _ ≤ ∫ p, cylinder M k e C (faceChart θ p) ∂gaussianParam at b
  rw [(faceChart_law θ).integral_comp' (cylinder M k e C)] at b
  exact (div_le_div_of_nonneg_right b he.le).trans (cylinder_bound M k he hc)

/-- Averaging all independent pairs does not change the cutoff estimate. -/
theorem empirical_marked_cutoff (θ : ℝ) (M k : ℕ) {L : ℕ} (hL : 0<L)
    {e C : ℝ} (he : 0<e) (hc : 0≤C) (hsmall : C*e≤1/2) :
    (∫ z : Fin L → Param, CircleSmoothStatic.empirical (discardedWeight θ e C M k) z
      ∂samples gaussianParam L)/e ≤ 4*C*2^k*cutoffCost M (k+1) := by
  change (∫ z : Fin L → Param, CircleSmoothStatic.empirical (discardedWeight θ e C M k) z ∂CircleSmoothStatic.draws gaussianParam L)/e ≤ _
  rw [CircleSmoothStatic.empirical_mean gaussianParam hL (discarded_integrable θ M k he hc hsmall)]
  exact marked_cutoff θ M k he hc hsmall

theorem readout_weighted (p : Param) (k : ℕ) : |p.1|^2 * size p^k ≤ size p^(k+2) := by
  have a : |p.1| ≤ size p := le_add_of_nonneg_right (sqrt_nonneg _)
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) a 2) (pow_nonneg (size_nonneg p) k)
  simpa only [pow_add,mul_comm (size p^k) (size p^2)] using b

def ample (θ : ℝ) (M : ℕ) : Set Param := {p | (faceChart θ p).1 ∈ regular M ∧
  (faceChart θ p).2 ≠ 0 ∧ |(faceChart θ p).2|≤M ∧ |(faceChart θ p).2|⁻¹≤M}

private theorem ample_meas (θ : ℝ) (M : ℕ) : MeasurableSet (ample θ M) := by
  have a := measurable_snd.comp (faceChart θ).measurable
  exact ((regular_measurable M).preimage (measurable_fst.comp (faceChart θ).measurable)).inter
    (((measurableSet_singleton (0:ℝ)).preimage a).compl.inter
      ((measurableSet_le a.abs measurable_const).inter (measurableSet_le a.abs.inv measurable_const)))

private theorem eventual_ample (θ : ℝ) : ∀ᵐ p ∂gaussianParam, ∀ᶠ n : ℕ in atTop, p ∈ ample θ n := by
  have := nullSingletonClass_gaussianReal (μ:=0) (by norm_num : (1:NNReal) ≠ 0)
  have h0 : ∀ᵐ a ∂normal, a ≠ 0 := by rw [ae_iff]; simp
  have h : ∀ᵐ p : Marks ∂markLaw.prod normal, ∀ᶠ n : ℕ in atTop,
      p.1 ∈ regular n ∧ p.2 ≠ 0 ∧ |p.2|≤n ∧ |p.2|⁻¹≤n := by
    have hr := measurePreserving_fst (ν:=normal) |>.quasiMeasurePreserving.tendsto_ae.eventually eventual_regular
    have hn := measurePreserving_snd (μ:=markLaw) |>.quasiMeasurePreserving.tendsto_ae.eventually h0
    filter_upwards [hr,hn] with p hp hzero
    filter_upwards [hp,tendsto_natCast_atTop_atTop.eventually_ge_atTop |p.2|,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop |p.2|⁻¹] with n h₁ h₂ h₃
    exact ⟨h₁,hzero,h₂,h₃⟩
  exact (faceChart_law θ).quasiMeasurePreserving.tendsto_ae.eventually h

/-- Physical seed cutoffs keep hidden vectors away from every training face,
the origin and infinity, and keep the absolute readout and tangent marks in a
compact subinterval of the positive half-line. -/
def compactBulk {N : ℕ} (θ : Fin N → ℝ) (M : ℕ) := ⋂ i, ample (θ i) M

theorem smooth_bulk_cutoff {N : ℕ} (θ : Fin N → ℝ) :
    Tendsto (fun M => ∫ p in (compactBulk θ M)ᶜ, radialMajorant p ∂gaussianParam) atTop (nhds 0) := by
  have h := radialMajorant_memLp (s:=1) (by norm_num) (by norm_num)
  have hi : Integrable radialMajorant gaussianParam := memLp_one_iff_integrable.mp (by simpa using h)
  have ma (M : ℕ) : MeasurableSet (compactBulk θ M) := MeasurableSet.iInter (fun i => ample_meas (θ i) M)
  have exhaust : ∀ᵐ p ∂gaussianParam, ∀ᶠ n : ℕ in atTop, p∈compactBulk θ n := by
    filter_upwards [ae_all_iff.mpr (fun i : Fin N => eventual_ample (θ i))] with p hp
    filter_upwards [eventually_all.mpr hp] with n hn
    exact mem_iInter.mpr hn
  have lim := tendsto_integral_of_dominated_convergence (fun p => ‖radialMajorant p‖)
    (fun M => hi.aestronglyMeasurable.indicator (ma M).compl) hi.norm
    (fun M => ae_of_all _ fun p => norm_indicator_le_norm_self _ _)
    (f:=fun _ => (0:ℝ)) (by
      filter_upwards [exhaust] with p hp
      apply tendsto_const_nhds.congr'
      filter_upwards [hp] with n hn
      simp [hn])
  simpa only [integral_indicator (ma _).compl,integral_zero] using lim

end CircleFiniteWidth.ReLUCutoff
