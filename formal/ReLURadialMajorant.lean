module
public import ReLUTubeProbability
import all CircleKernelIdentification
import all MirroredMoments
import all SmoothCoercivity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic

/-! The apparent radial pole of the moving population row in hidden dimension two. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real MirrorParity CircleKernelIdentification
open CircleFiniteWidth.SmoothCoercivity
namespace CircleFiniteWidth.ReLUTubeProbability

def hiddenRadius (w : Plane) := √(w.1^2+w.2^2)
def size (p : Param) := |p.1|+hiddenRadius p.2
def radialMajorant (p : Param) := size p^2 + size p^3 / hiddenRadius p.2

theorem hiddenRadius_ge (w : Plane) : ‖w‖ ≤ hiddenRadius w := by
  rw [Prod.norm_def,max_le_iff]
  constructor <;> apply Real.le_sqrt_of_sq_le <;> simp only [Real.norm_eq_abs,sq_abs] <;> nlinarith [sq_nonneg w.1,sq_nonneg w.2]

/-- The standard planar Gaussian density is bounded by one relative to Lebesgue measure. -/
theorem normal_le_volume : gaussianReal 0 1 ≤ volume := by
    rw [gaussianReal_of_var_ne_zero _ (by norm_num)]
    refine (withDensity_mono (g:=1) ?_).trans_eq withDensity_one
    filter_upwards with x
    change ENNReal.ofReal (gaussianPDFReal 0 1 x) ≤ 1
    rw [ENNReal.ofReal_le_one]
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    have hs : 1 ≤ √(2*π) := Real.one_le_sqrt.mpr (by linarith [pi_gt_three])
    have he : exp (-x^2/2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs) (exp_nonneg _)).trans (by simpa using he)

private theorem pair_le_volume : standardPair ≤ volume := Measure.prod_mono normal_le_volume normal_le_volume

/-- Hidden-radius reciprocal has all Gaussian moments strictly below dimension two. -/
theorem inverse_radius_moment {s : ℝ} (hs : 0<s) (hu : s<2) :
    Integrable (fun w => (hiddenRadius w) ^ (-s)) standardPair := by
  let B := Metric.ball (0:Plane) 1
  have meas : Measurable (fun w => (hiddenRadius w)^(-s)) := by unfold hiddenRadius; fun_prop
  have hn : ∀ w : Plane, 0≤hiddenRadius w := fun _ => sqrt_nonneg _
  have dim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  have ae0 : ∀ᵐ w ∂(volume : Measure Plane), w ≠ 0 := by rw [ae_iff]; simp
  have near : IntegrableOn (fun w => (hiddenRadius w)^(-s)) B volume := by
    refine integrableOn_ball_of_norm_le_rpow (by rw [dim]; decide) (C:=1) (α:=s) (by rw [dim]; exact_mod_cast hu) ?_
      meas.aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae (s:=B) ae0] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (hn _) _),one_mul]
    exact rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hw) (hiddenRadius_ge _) (neg_nonpos.mpr hs.le)
  have near' := near.mono_measure pair_le_volume
  have far : IntegrableOn (fun w => (hiddenRadius w)^(-s)) Bᶜ standardPair := by
    apply (integrable_const (μ:=standardPair.restrict Bᶜ) (1:ℝ)).mono' meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=standardPair) (Metric.isOpen_ball (x:=0) (ε:=1)).measurableSet.compl] with w hw
    have hw' : 1 ≤ ‖w‖ := by simpa [B,Metric.mem_ball,dist_zero_right] using hw
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (hn _) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (hw'.trans (hiddenRadius_ge _)) (neg_nonpos.mpr hs.le)
  exact integrableOn_univ.mp (by simpa using (integrableOn_union.mpr ⟨near',far⟩))

private theorem polynomial_L2 : MemLp (fun p => energy p) 2 gaussianParam := by
  apply (integrable_norm_rpow_iff (by unfold energy; fun_prop) (by norm_num : (2:ENNReal)≠0) (by norm_num)).1
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
  simpa only [Real.norm_eq_abs,fun p => abs_of_nonneg (energy_nonneg p)] using energy_pow_integrable 2

/-- Uniform integrability exponent for the whole physical radial envelope. -/
theorem radialMajorant_memLp {s : ℝ} (hs : 0<s) (hu : s<2) :
    MemLp radialMajorant (ENNReal.ofReal s) gaussianParam := by
  let v := ENNReal.ofReal s
  have hv : v ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hs
  have hvt : v.toReal = s := ENNReal.toReal_ofReal hs.le
  have term : MemLp (fun p : Param => |p.1|^3 / hiddenRadius p.2) v gaussianParam := by
    have meas : Measurable (fun p : Param => |p.1|^3/hiddenRadius p.2) := by unfold hiddenRadius; fun_prop
    apply (integrable_norm_rpow_iff meas.aestronglyMeasurable hv ENNReal.ofReal_ne_top).1
    have ha : Integrable (fun a : ℝ => |a|^(3*s)) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal' (μ:=0) (v:=1) (ENNReal.ofReal (3*s)) ENNReal.ofReal_ne_top).integrable_norm_rpow'
      simpa [ENNReal.toReal_ofReal hs.le,Real.norm_eq_abs] using h
    apply (ha.mul_prod (inverse_radius_moment hs hu)).congr
    filter_upwards with p
    simp only [Real.norm_eq_abs,abs_div,abs_pow,abs_abs,hvt]
    have r0 : 0≤hiddenRadius p.2 := sqrt_nonneg _
    rw [abs_of_nonneg r0,div_rpow (by positivity) r0,Real.rpow_neg r0,div_eq_mul_inv]
    rw [← Real.rpow_natCast (|p.1|) 3,← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have poly : MemLp energy v gaussianParam := polynomial_L2.mono_exponent (by
    change ENNReal.ofReal s ≤ 2
    exact_mod_cast (ENNReal.ofReal_le_ofReal hu.le))
  apply ((poly.const_mul 10).add (term.const_mul 8)).of_le
  · unfold radialMajorant size hiddenRadius; fun_prop
  · filter_upwards with p
    let a := |p.1|
    let r := hiddenRadius p.2
    have hr : 0≤r := sqrt_nonneg _
    have ha : 0≤a := abs_nonneg _
    have hz : a^2+r^2=energy p := by
      simp [a,r,energy,hiddenRadius,sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h2 : (a+r)^2≤2*energy p := by nlinarith [sq_nonneg (a-r)]
    change ‖(a+r)^2+(a+r)^3/r‖ ≤ ‖10*energy p+8*(a^3/r)‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      abs_of_nonneg (by have := energy_nonneg p; positivity)]
    by_cases h : r=0
    · simp only [h,div_zero,add_zero,mul_zero] at *
      nlinarith [energy_nonneg p]
    have hr' : 0<r := lt_of_le_of_ne hr (Ne.symm h)
    rcases le_total a r with har | hra
    · have cub := pow_le_pow_left₀ (add_nonneg ha hr) (by linarith : a+r≤2*r) 3
      have bv : (a+r)^3/r ≤ 8*energy p := by
        apply (div_le_iff₀ hr').mpr; nlinarith [mul_nonneg (sq_nonneg a) hr,congrArg (· * r) hz]
      linarith [div_nonneg (pow_nonneg ha 3) hr]
    · have cub := pow_le_pow_left₀ (add_nonneg ha hr) (by linarith : a+r≤2*a) 3
      have bv := div_le_div_of_nonneg_right cub hr
      rw [show (2*a)^3/r=8*(a^3/r) by ring] at bv
      linarith [energy_nonneg p]

end CircleFiniteWidth.ReLUTubeProbability
