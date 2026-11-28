module
public import ReLUPhysicalMarks
import all ReLUPhysicalMarks
import all ReLUMarkedConvergence
import all SmoothCoercivity
import Mathlib.Tactic

/-! Conditioning on the marked neuron allows every other initial neuron and
the choice of Clarke trajectory to influence its motion. Rescaled tube
integration does not require exchangeability of the chosen paths. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Real MirrorParity
open scoped Topology
namespace CircleFiniteWidth.ReLUTubeMeasure

def split (θ : ℝ) {n : ℕ} (j : Fin (n+1)) :
    ReLUExperiment.Sample (n+1) ≃ᵐ Marks × ReLUExperiment.Sample n :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Param) j).trans
    ((faceChart θ).prodCongr (MeasurableEquiv.refl _))

theorem split_law (θ : ℝ) {n : ℕ} (j : Fin (n+1)) :
    MeasurePreserving (split θ j) (ReLUExperiment.law (n+1)) ((markLaw.prod normal).prod (ReLUExperiment.law n)) :=
  ((faceChart_law θ).prod (MeasurePreserving.id _)).comp (measurePreserving_piFinSuccAbove _ j)

def insert (θ e : ℝ) {n : ℕ} (j : Fin (n+1)) (p : Marks) (z : ReLUExperiment.Sample n) :=
  (split θ j).symm ((p.1,e*p.2),z)

theorem insert_mark (θ : ℝ) {n : ℕ} (j : Fin (n+1)) (p : Marks) (z : ReLUExperiment.Sample n) :
    mark θ (insert θ (physicalScale (n+1)) j p z) j = p := by
  have he : 0<physicalScale (n+1) := by dsimp [physicalScale]; positivity
  have id := congrArg Prod.fst ((split θ j).apply_symm_apply ((p.1,physicalScale (n+1)*p.2),z))
  change faceChart θ (insert θ (physicalScale (n+1)) j p z j) = _ at id
  change shrink (physicalScale (n+1)) (faceChart θ _) = _
  rw [id]
  simp [shrink,he.ne']

def conditional (θ e : ℝ) {n : ℕ} (j : Fin (n+1)) (d : ReLUExperiment.Sample (n+1) → ℝ) (p : Marks) :=
  ∫ z, d (insert θ e j p z) ∂ReLUExperiment.law n

theorem insert_measurable (θ e : ℝ) {n : ℕ} (j : Fin (n+1)) :
    Measurable (fun p : Marks × ReLUExperiment.Sample n => insert θ e j p.1 p.2) := by
  exact (split θ j).symm.measurable.comp
    (((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).const_mul e)).prodMk measurable_snd)

theorem conditional_measurable (θ e : ℝ) {n : ℕ} (j : Fin (n+1)) {d : ReLUExperiment.Sample (n+1) → ℝ}
    (md : Measurable d) : Measurable (conditional θ e j d) :=
  (md.comp (insert_measurable θ e j)).stronglyMeasurable.integral_prod_right'.measurable

theorem conditional_bound (θ e : ℝ) {n : ℕ} (j : Fin (n+1)) (d : ReLUExperiment.Sample (n+1) → ℝ)
    (p : Marks) {B : ℝ} (h : ∀ z, |d (insert θ e j p z)|≤B) :
    |conditional θ e j d p|≤B := by
  unfold conditional
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  exact integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
    (integrable_const B) (ae_of_all _ h) |>.trans_eq (by simp)

theorem insert_integral (θ : ℝ) {n : ℕ} (j : Fin (n+1)) (d : ReLUExperiment.Sample (n+1) → ℝ)
    (md : Measurable d) (K : ℝ) (bk : ∀ z, |d z|≤K) (B : Marks → ℝ)
    (bi : Integrable B limitingMarks) (dom : ∀ z, |d z|≤B (mark θ z j)) :
    (∫ z, d z ∂ReLUExperiment.law (n+1))/physicalScale (n+1) =
      ∫ p, density (physicalScale (n+1)*p.2)*conditional θ (physicalScale (n+1)) j d p ∂limitingMarks := by
  let e := physicalScale (n+1)
  have he : 0<e := by dsimp [e,physicalScale];positivity
  let F := conditional θ e j d
  have mF := conditional_measurable θ e j md
  have absF (p) : |F p|≤K := conditional_bound θ e j d p (fun z => bk _)
  have iF : Integrable F limitingMarks := bi.mono' mF.aestronglyMeasurable (ae_of_all _ fun p =>
    conditional_bound θ e j d p (fun z => by simpa only [e,insert_mark] using dom (insert θ e j p z)))
  have ii : Integrable (fun p => d ((split θ j).symm p)) ((markLaw.prod normal).prod (ReLUExperiment.law n)) :=
    (integrable_const K).mono' (md.comp (split θ j).symm.measurable).aestronglyMeasurable (ae_of_all _ (fun p => bk _))
  have eq (p : Marks) (z : ReLUExperiment.Sample n) : insert θ e j (shrink e p) z = (split θ j).symm (p,z) := by
    unfold insert shrink
    simp [show e*(p.2/e)=p.2 by field_simp]
  have id : (∫ z, d z ∂ReLUExperiment.law (n+1)) = ∫ p, F (shrink e p) ∂markLaw.prod normal := by
    rw [←((split_law θ j).symm _).integral_comp' d,integral_prod _ ii]
    apply integral_congr_ae
    exact ae_of_all _ (fun p => by unfold F conditional; simp_rw [eq])
  rw [id,marked_rescale markLaw F mF K absF iF he]
  exact mul_div_cancel_left₀ _ he.ne'

theorem average_bound {n : ℕ} (f : Fin (n+1) → ℝ) {b : ℝ} (bd : ∀ j,|f j|≤b) :
    |(∑ j, f j)/(n+1:ℕ)|≤b := by
  have hn : 0<((n+1:ℕ):ℝ) := by positivity
  rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ => bd j).trans_eq (by simp [mul_comm]))

/-- A fixed rescaled mark can be tested against any sequence of other seeds
and any choice of its neuron index. Pointwise stability almost everywhere
in the limiting mark law then controls the signed average in the original
finite networks. The test may already include its common good-event
indicator and a compact cutoff. -/
theorem adaptive_limit (θ : ℝ)
    (d : (n : ℕ) → Fin (n+1) → ReLUExperiment.Sample (n+1) → ℝ)
    (md : ∀ n j, Measurable (d n j)) (K : ℝ) (bk : ∀ n j z, |d n j z|≤K)
    (B : Marks → ℝ) (bi : Integrable B limitingMarks)
    (dom : ∀ n j z, |d n j z|≤B (mark θ z j))
    (stable : ∀ᵐ p ∂limitingMarks, ∀ η : ℝ, 0<η → ∀ᶠ n : ℕ in atTop,
      ∀ j z, mark θ z j=p → |d n j z|≤η) :
    Tendsto (fun n : ℕ => ∫ z, (∑ j, d n j z)/(((n+1:ℕ):ℝ)*physicalScale (n+1))
      ∂ReLUExperiment.law (n+1)) atTop (𝓝 0) := by
  let e := fun n : ℕ => physicalScale (n+1)
  let A := fun n p => (∑ j, conditional θ (e n) j (d n j) p)/((n+1:ℕ):ℝ)
  let W := fun n (p : Marks) => density (e n*p.2)*A n p
  have pos (n : ℕ) : 0<e n := by dsimp [e,physicalScale]; positivity
  have mA (n : ℕ) : Measurable (A n) := (Finset.measurable_sum _ (fun j _ =>
    conditional_measurable θ (e n) j (md n j))).div_const _
  have bA (n : ℕ) (p : Marks) : |A n p| ≤ B p := by
    refine average_bound _ (fun j => conditional_bound θ (e n) j (d n j) p ?_)
    intro z
    simpa only [e,insert_mark] using dom n j (insert θ (e n) j p z)
  have to_0 : ∀ᵐ p ∂limitingMarks, Tendsto (fun n => A n p) atTop (𝓝 0) := by
    filter_upwards [stable] with p hp
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [hp (δ/2) (by positivity)] with n h
    rw [Real.dist_eq,sub_zero]
    refine (average_bound _ (fun j => conditional_bound θ (e n) j (d n j) p ?_)).trans_lt (half_lt_self hd)
    exact fun z => h j _ (insert_mark θ j p z)
  have zero : Tendsto e atTop (𝓝 0) :=
    scale_limits.2.1.comp (tendsto_add_atTop_nat 1)
  have w0 : ∀ᵐ p ∂limitingMarks, Tendsto (fun n => W n p) atTop (𝓝 0) := by
    filter_upwards [to_0] with p hp
    have z : Tendsto (fun n => density (e n*p.2)) atTop (𝓝 (density 0)) :=
      (density_continuous.tendsto 0).comp (by simpa using zero.mul_const p.2)
    simpa only [mul_zero] using z.mul hp
  have mden (n : ℕ) : Measurable (fun p : Marks => density (e n*p.2)) :=
    density_continuous.measurable.comp (measurable_snd.const_mul _)
  have ww := tendsto_integral_of_dominated_convergence (μ:=limitingMarks) (F:=W) (f:=fun _ => (0:ℝ))
    (fun p => density 0 * B p) (fun n => ((mden n).mul (mA n)).aestronglyMeasurable)
    (bi.const_mul _) (fun n => ae_of_all _ fun p => by
      change ‖density (e n*p.2)*A n p‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg ..)]
      exact mul_le_mul (density_le _) (bA n p) (abs_nonneg _) (gaussianPDFReal_nonneg ..)) w0
  rw [integral_zero] at ww
  apply ww.congr
  intro n
  have ii (j) : Integrable (d n j) (ReLUExperiment.law (n+1)) :=
    (integrable_const K).mono' (md n j).aestronglyMeasurable (ae_of_all _ (bk n j))
  have ci (j : Fin (n+1)) : Integrable (conditional θ (e n) j (d n j)) limitingMarks :=
    bi.mono' (conditional_measurable θ (e n) j (md n j)).aestronglyMeasurable (ae_of_all _ fun p =>
      conditional_bound θ (e n) j (d n j) p (fun z => by simpa only [e,insert_mark] using dom n j (insert θ (e n) j p z)))
  have wi (j : Fin (n+1)) := (ci j).bdd_mul (mden n).aestronglyMeasurable (c:=density 0)
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg ..)]; exact density_le _)
  change (∫ p, density (e n*p.2)*((∑ j, conditional θ (e n) j (d n j) p)/((n+1:ℕ):ℝ)) ∂limitingMarks) = _
  simp_rw [←mul_div_assoc,Finset.mul_sum]
  rw [integral_div,integral_finsetSum _ (fun j _ => wi j),integral_div,integral_finsetSum _ (fun j _ => ii j)]
  have one (j : Fin (n+1)) : (∫ p, density (e n*p.2)*conditional θ (e n) j (d n j) p ∂limitingMarks) =
      (∫ z, d n j z ∂ReLUExperiment.law (n+1))/e n :=
    (insert_integral θ j (d n j) (md n j) K (bk n j) B bi (dom n j)).symm
  simp_rw [one,←Finset.sum_div]
  change _ = _ / (((n+1:ℕ):ℝ)*e n)
  ring

/-- Sequential trajectory comparisons at a fixed mark imply the uniform
over-index estimate needed by the conditional integration theorem. -/
theorem fixed_mark_uniform {θ : ℝ} {p : Marks}
    {G : (n : ℕ) → Set (ReLUExperiment.Sample (n+1))}
    {d : (n : ℕ) → Fin (n+1) → ReLUExperiment.Sample (n+1) → ℝ}
    (seq : ∀ (a : ℕ → ℕ), Tendsto a atTop atTop → ∀ (j : (k : ℕ) → Fin (a k+1))
      (z : (k : ℕ) → ReLUExperiment.Sample (a k+1)), (∀ k, z k ∈ G (a k)) →
      (∀ k, mark θ (z k) (j k)=p) → Tendsto (fun k => d (a k) (j k) (z k)) atTop (𝓝 0)) :
    ∀ η : ℝ, 0<η → ∀ᶠ n : ℕ in atTop, ∀ j z, z∈G n → mark θ z j=p → |d n j z|≤η := by
  intro η hη
  by_contra! bad
  obtain ⟨a,ha,fail⟩ := exists_seq_forall_of_frequently bad
  choose j z good marked large using fail
  have lim := seq a ha j z good marked
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp lim η hη).exists
  exact (large k).not_ge (by simpa [Real.dist_eq] using hk.le)

end CircleFiniteWidth.ReLUTubeMeasure
