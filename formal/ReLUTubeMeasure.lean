module
public import SmoothPopulationSlope
public import SmoothStaticTaylor
import all SmoothCoercivity
import all SmoothStaticTaylor
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! Thin Gaussian normal strips with independent readout and tangent marks.
The rescaled sample mean has an exact change of variables for its mean;
its centered second moment decreases like the reciprocal of the expected
number of samples in the strip. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal
namespace CircleFiniteWidth.ReLUTubeMeasure

abbrev normal := gaussianReal 0 1
abbrev density := gaussianPDFReal 0 1

theorem density_le (x : ℝ) : density x ≤ density 0 := by
  unfold density gaussianPDFReal
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  norm_num
  nlinarith [sq_nonneg x]


theorem density_continuous : Continuous density := by unfold density gaussianPDFReal; fun_prop

theorem normal_rescale (e : ℝ) (he : 0<e) (F : ℝ → ℝ) :
    (∫ x, F (x/e) ∂normal) = e * ∫ u, density (e*u)*F u := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  have h := Measure.integral_comp_div (fun u => density (e*u)*F u) e
  have cancel (x : ℝ) : e*(x/e)=x := by field_simp
  simpa only [abs_of_pos he,smul_eq_mul,cancel] using h

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

def shrink (e : ℝ) (p : Ω × ℝ) : Ω × ℝ := (p.1,p.2/e)

theorem marked_rescale (F : Ω × ℝ → ℝ) (mf : Measurable F) (K : ℝ) (bk : ∀ p, |F p|≤K)
    (fi : Integrable F (ν.prod volume)) {e : ℝ} (he : 0<e) :
    (∫ p, F (shrink e p) ∂ν.prod normal) =
      e * ∫ p, density (e*p.2)*F p ∂ν.prod volume := by
  have mz : Measurable (shrink (Ω:=Ω) e) := measurable_fst.prodMk (measurable_snd.div_const _)
  have ii : Integrable (fun p => F (shrink e p)) (ν.prod normal) :=
    (integrable_const K).mono' (mf.comp mz).aestronglyMeasurable (ae_of_all _ (fun p => bk _))
  have mp : Measurable (fun p : Ω × ℝ => density (e*p.2)) :=
    density_continuous.measurable.comp (measurable_snd.const_mul _)
  have iw := fi.bdd_mul mp.aestronglyMeasurable (c:=density 0) (ae_of_all _ (fun _ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg ..)]; exact density_le _))
  rw [integral_prod _ ii,integral_prod _ iw,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun p => normal_rescale e he (fun u => F (p,u)))

theorem marked_mean_limit (F : Ω × ℝ → ℝ) (mf : Measurable F) (K : ℝ) (bk : ∀ p, |F p|≤K)
    (fi : Integrable F (ν.prod volume)) (e : ℕ → ℝ) (he : ∀ᶠ n in atTop, 0<e n)
    (zero : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => (∫ p, F (shrink (e n) p) ∂ν.prod normal)/(e n)) atTop
      (𝓝 (density 0*(∫ p, F p ∂ν.prod volume))) := by
  rw [←integral_const_mul]
  have bound (n : ℕ) (p : Ω × ℝ) : ‖density (e n*p.2)*F p‖ ≤ density 0*‖F p‖ := by
    rw [norm_mul,Real.norm_eq_abs (density _),abs_of_nonneg (gaussianPDFReal_nonneg ..)]
    exact mul_le_mul_of_nonneg_right (density_le _) (norm_nonneg _)
  have result := tendsto_integral_of_dominated_convergence (μ:=ν.prod volume)
    (F:=fun n (p : Ω × ℝ) => density (e n*p.2)*F p) (f:=fun p => density 0*F p)
    (fun p => density 0*‖F p‖)
    (fun n => (Measurable.mul (density_continuous.measurable.comp (measurable_snd.const_mul _)) mf).aestronglyMeasurable)
    (fi.norm.const_mul _) (fun n => ae_of_all _ (bound n)) (ae_of_all _ (fun p => by
      have lim := (density_continuous.tendsto 0).comp (by simpa using zero.mul_const p.2)
      exact lim.mul_const (F p)))
  apply result.congr'
  filter_upwards [he] with n hn
  rw [marked_rescale ν F mf K bk fi hn,mul_div_cancel_left₀ _ hn.ne']

/-- Transport Cartesian initial neurons into (readout,tangent) and normal
coordinates at a circle direction. The normal is the last coordinate. -/
def faceChart (θ : ℝ) : MirrorParity.Param ≃ᵐ (ℝ × ℝ) × ℝ :=
  (SmoothPopulationSlope.rotateSeed (-θ)).trans
    (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)

theorem faceChart_law (θ : ℝ) : MeasurePreserving (faceChart θ)
    SmoothCoercivity.gaussianParam ((normal.prod normal).prod normal) := by
  have m : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
      (normal.prod normal) (normal.prod normal) := Measure.measurePreserving_swap
  exact ((measurePreserving_prodAssoc normal normal normal).symm _).comp
    (((MeasurePreserving.id normal).prod m).comp (SmoothPopulationSlope.rotateSeed_law (-θ)))

theorem faceChart_coords (θ : ℝ) (p : MirrorParity.Param) :
    faceChart θ p = ((p.1, -sin θ*p.2.1+cos θ*p.2.2), cos θ*p.2.1+sin θ*p.2.2) := by
  change ((p.1, (SmoothPopulationSlope.rotate (-θ) p.2).2), (SmoothPopulationSlope.rotate (-θ) p.2).1) = _
  rw [SmoothPopulationSlope.rotate_coords]
  simp [sub_eq_add_neg]

/-- The variance of the empirical marked strip integral is at most the
Lebesgue squared-test mass times φ(0)/(Lε). This also applies to bounded
measurable test functions with jumps at the characteristic thresholds. -/
theorem marked_variance {L : ℕ} (hL : 0<L) {e : ℝ} (he : 0<e)
    (F : Ω × ℝ → ℝ) (mf : Measurable F) (K : ℝ) (bk : ∀ p, |F p|≤K)
    (fi : Integrable (fun p => (F p)^2) (ν.prod volume)) :
    let f := fun p => F (shrink e p)/e
    (∫ z, (CircleSmoothStatic.empirical (L:=L) f z-∫ p, f p ∂ν.prod normal)^2
      ∂CircleSmoothStatic.draws (ν.prod normal) L) ≤
        (density 0 * ∫ p, (F p)^2 ∂ν.prod volume)/((L:ℝ)*e) := by
  have mz : Measurable (shrink (Ω:=Ω) e) := measurable_fst.prodMk (measurable_snd.div_const _)
  let X := fun p => F (shrink e p)
  have hi : MemLp X 2 (ν.prod normal) :=
    MemLp.of_bound (mf.comp mz).aestronglyMeasurable K (ae_of_all _ (fun p => bk _))
  have hi' : MemLp (fun p => X p/e) 2 (ν.prod normal) := by
    simpa only [div_eq_mul_inv] using hi.mul_const e⁻¹
  have sum := CircleSmoothStatic.scalar_variance (ν.prod normal) hL hi'
  dsimp only
  rw [sum]
  have v := variance_le_expectation_sq hi'.aestronglyMeasurable
  change variance (fun p => X p/e) (ν.prod normal) ≤ ∫ p, (X p/e)^2 ∂ν.prod normal at v
  simp only [div_pow,integral_div] at v
  have bk' (p) : |(F p)^2|≤K^2 := by
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs (F p)]
    exact pow_le_pow_left₀ (abs_nonneg _) (bk p) _
  have eq := marked_rescale ν (fun p => (F p)^2) (mf.pow_const 2) (K^2) bk' fi he
  change (∫ p, X p^2 ∂ν.prod normal) = _ at eq
  rw [eq] at v
  have mp : Measurable (fun p : Ω × ℝ => density (e*p.2)) :=
    density_continuous.measurable.comp (measurable_snd.const_mul _)
  have iw := fi.bdd_mul mp.aestronglyMeasurable (c:=density 0) (ae_of_all _ (fun _ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg ..)]; exact density_le _))
  have bound := integral_mono iw (fi.const_mul (density 0))
    (fun p => mul_le_mul_of_nonneg_right (density_le _) (sq_nonneg _))
  rw [integral_const_mul] at bound
  have hl : 0<(L:ℝ) := by exact_mod_cast hL
  apply (div_le_div_of_nonneg_right v hl.le).trans
  calc
    _ = (∫ p, density (e*p.2)*F p^2 ∂ν.prod volume)/((L:ℝ)*e) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right bound (by positivity)

end CircleFiniteWidth.ReLUTubeMeasure
