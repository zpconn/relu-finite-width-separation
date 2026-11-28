module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

/-! The exact law of the sum of squared independent standard Gaussian readouts.
The shape is half the number of coordinates, and the second Gamma parameter is
the rate. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped Topology ENNReal
namespace CircleFiniteWidth.ReLUErlang

def reads (ι : Type*) [Fintype ι] := Measure.pi (fun _ : ι => gaussianReal 0 1)
def squares {ι : Type*} [Fintype ι] (x : ι → ℝ) := ∑ i, (x i)^2

theorem one_mgf (t : ℝ) :
    mgf (fun x : ℝ => x^2) (gaussianReal 0 1) t =
    (sqrt (2*π))⁻¹ * sqrt (π/(1/2-t)) := by
  rw [mgf,integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,mul_assoc,←exp_add]
  conv_lhs => enter [2,x];rw [show -x^2/2 + t*x^2 = -(1/2-t)*x^2 by ring]
  rw [integral_const_mul,integral_gaussian]

theorem squares_mgf {ι : Type*} [Fintype ι] {k : ℕ} (hk : Fintype.card ι=2*k)
    {t : ℝ} (ht : t<1/2) :
    mgf squares (reads ι) t = (1/(1-2*t))^k := by
  simp only [mgf,squares,Finset.mul_sum,Real.exp_sum,reads]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => exp (t*x^2))]
  change (mgf (fun x : ℝ => x^2) (gaussianReal 0 1) t)^Fintype.card ι = _
  rw [one_mgf,hk,pow_mul,mul_pow,inv_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (div_nonneg pi_pos.le (sub_pos.mpr ht).le)]
  congr 1
  field_simp [pi_ne_zero,show 1/2-t ≠ 0 by linarith,show 1-2*t ≠ 0 by linarith]

theorem gamma_mgf {k : ℕ} (hk : 0<k) {t : ℝ} (ht : t<1/2) :
    mgf id (gammaMeasure k (1/2)) t = (1/(1-2*t))^k := by
  have hkp : 0<(k:ℝ) := by exact_mod_cast hk
  have hrate : (0:ℝ)<1/2 := by norm_num
  rw [mgf,gammaMeasure]
  change (∫ x : ℝ, exp (t*x) ∂volume.withDensity (fun x => ENNReal.ofReal (gammaPDFReal k (1/2) x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gammaPDFReal _ _).ennreal_ofReal) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hkp hrate _),smul_eq_mul]
  have fn : (fun x : ℝ => gammaPDFReal k (1/2) x*exp (t*x)) =
      (Ici (0:ℝ)).indicator (fun x => ((1/2:ℝ)^(k:ℝ)/Gamma k)*(x^((k:ℝ)-1)*exp (-((1/2-t)*x)))) := by
    funext x
    by_cases hx : 0≤x
    · simp only [Set.indicator_of_mem (show x∈Ici (0:ℝ) from hx),gammaPDFReal,ite_eq_left hx,mul_assoc,←exp_add]
      congr 3;ring
    · simp [hx,Set.mem_Ici,gammaPDFReal]
  rw [fn,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi hkp (sub_pos.mpr ht),rpow_natCast,rpow_natCast]
  have G := (Gamma_pos_of_pos hkp).ne'
  rw [show (1/2:ℝ)^k / Gamma k *((1/(1/2-t))^k*Gamma k) =
        ((1/2:ℝ)*(1/(1/2-t)))^k by rw [mul_pow];field_simp [G]]
  congr 1;field_simp [show 1/2-t≠0 by linarith,show 1-2*t≠0 by linarith]


/-- An open interval around zero suffices for uniqueness. This formulation
avoids any conditions on positive exponential moments past the singularity. -/
theorem law_of_mgf_left {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (mX : Measurable X) (mY : Measurable Y)
    (hpos : ∀ t : ℝ, t<1/2 → 0<mgf X μ t)
    (h : ∀ t : ℝ, t<1/2 → mgf X μ t=mgf Y ν t) : μ.map X = ν.map Y := by
  have subX : Iio (1/2:ℝ) ⊆ interior (integrableExpSet X μ) :=
    interior_maximal (fun t ht => mgf_pos_iff.mp (hpos t ht)) isOpen_Iio
  have subY : Iio (1/2:ℝ) ⊆ interior (integrableExpSet Y ν) :=
    interior_maximal (fun t ht => mgf_pos_iff.mp ((h t ht) ▸ hpos t ht)) isOpen_Iio
  have open_strip : Set.EqOn (complexMGF X μ) (complexMGF Y ν) {z : ℂ | z.re<1/2} := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_complexMGF.mono (fun z hz => subX hz))
      (analyticOnNhd_complexMGF.mono (fun z hz => subY hz))
      ((convex_Iio (1/2:ℝ)).linear_preimage Complex.reLm).isPreconnected
      (z₀:=(0:ℂ)) (by change (0:ℝ)<1/2;norm_num)
    have real_eq : ∃ᶠ (x : ℝ) in 𝓝[≠] (0:ℝ), complexMGF X μ x = complexMGF Y ν x := by
      apply Filter.Eventually.frequently
      filter_upwards [(nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)) (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with x hx
      simp only [complexMGF_ofReal,h x hx]
    rw [frequently_iff_seq_forall] at real_eq ⊢
    obtain ⟨xs,hxs,heq⟩ := real_eq
    refine ⟨fun n => (xs n:ℂ),?_,heq⟩
    rw [tendsto_nhdsWithin_iff] at hxs ⊢
    exact ⟨by simpa only [Function.comp_def,Complex.ofReal_zero] using ((Complex.continuous_ofReal.tendsto (0:ℝ)).comp hxs.1),by simpa using hxs.2⟩
  apply Measure.ext_of_charFun
  funext t
  rw [←complexMGF_mul_I mX.aemeasurable,←complexMGF_mul_I mY.aemeasurable]
  exact open_strip (by simp)

/-- The actual product Gaussian distribution is sent to the Erlang law.
For two coordinates this is the exponential distribution of rate one-half. -/
theorem squares_law {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0<k)
    (hcard : Fintype.card ι = 2*k) :
    (reads ι).map squares = gammaMeasure k (1/2) := by
  let : IsProbabilityMeasure (reads ι) := (inferInstance : IsProbabilityMeasure (Measure.pi _))
  let := isProbabilityMeasure_gammaMeasure (by exact_mod_cast hk : 0<(k:ℝ)) (by norm_num : (0:ℝ)<1/2)
  have mx : Measurable (@squares ι _) := by unfold squares;fun_prop
  simpa using law_of_mgf_left (μ:=reads ι) (ν:=gammaMeasure k (1/2)) mx measurable_id
    (fun t ht => by rw [squares_mgf hcard ht];exact pow_pos (one_div_pos.mpr (by linarith)) _)
    (fun t ht => (squares_mgf hcard ht).trans (gamma_mgf hk ht).symm)


private theorem monomial_bound {n : ℕ} (hn : 0<n) {z : ℝ} (hz : 0≤z) :
    z^n*exp (-z) ≤ ((n:ℝ)/exp 1)^n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have h : z/(n:ℝ) ≤ exp (z/n-1) := by linarith [add_one_le_exp (z/n-1)]
  have hpow := pow_le_pow_left₀ hz (show z ≤ (n:ℝ)*exp (z/n-1) by
    simpa only [mul_comm (exp _)] using (div_le_iff₀ hn').mp h) n
  calc z^n*exp (-z) ≤ ((n:ℝ)*exp (z/n-1))^n*exp (-z) :=
         mul_le_mul_of_nonneg_right hpow (exp_pos _).le
       _ = ((n:ℝ)/exp 1)^n := by
         rw [mul_pow,←exp_nat_mul,div_pow,←exp_nat_mul,mul_assoc,←exp_add,show (n:ℝ)^n / exp ((n:ℝ)*1) = (n:ℝ)^n * exp (-((n:ℝ)*1)) by rw [exp_neg,div_eq_mul_inv]]
         congr 2
         field_simp;ring

/-- A global density bound uniform over all translations used in the
conditional experiment. The `n+1` shape avoids a singular bound at n=0. -/
theorem density_bound {n : ℕ} (hn : 0<n) (x : ℝ) :
    gammaPDFReal (n+1) (1/2) x ≤ 1/(2*sqrt (2*π*n)) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hfac : 0<(n.factorial:ℝ) := by positivity
  by_cases hx : 0≤x
  · have h := monomial_bound hn (show 0≤x/2 by linarith)
    have S := Stirling.le_factorial_stirling n
    rw [gammaPDFReal,ite_eq_left hx,show ((n:ℝ)+1)-1=(n:ℝ) by ring,
      show (1/2:ℝ)^((n:ℝ)+1)=((1/2:ℝ)^n)*(1/2) by rw [rpow_add (by norm_num),rpow_natCast,rpow_one],
      rpow_natCast,Gamma_nat_eq_factorial]
    have d : 0<sqrt (2*π*n) := by positivity
    calc _ = ((x/2)^n*exp (-(x/2)))/(2*(n.factorial:ℝ)) := by
           simp only [div_pow,one_pow];ring_nf
         _ ≤ ((n:ℝ)/exp 1)^n/(2*(n.factorial:ℝ)) := div_le_div_of_nonneg_right h (by positivity)
         _ ≤ 1/(2*sqrt (2*π*n)) := by
           rw [div_le_div_iff₀ (by positivity) (by positivity)]
           linarith only [S]
  · simp only [gammaPDFReal,ite_eq_right hx]; positivity

theorem interval_bound {n : ℕ} (hn : 0<n) (l r : ℝ) :
    gammaMeasure (n+1) (1/2) (Icc l r) ≤
      ENNReal.ofReal (1/(2*sqrt (2*π*n))) * ENNReal.ofReal (r-l) := by
  rw [gammaMeasure,withDensity_apply _ measurableSet_Icc]
  calc _ ≤ ∫⁻ _ in Icc l r, ENNReal.ofReal (1/(2*sqrt (2*π*n))) :=
         lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (density_bound hn x))
       _ = _ := by simp [Real.volume_Icc]


/-- Conditional on any value of the offset, the Gaussian-square interval
has the same upper bound. The two factors are the height and length. -/
theorem affine_bound {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0<n)
    (hcard : Fintype.card ι=2*(n+1)) (d c δ : ℝ) (hc : 0<c) :
    reads ι {x | |d+c*squares x|≤δ} ≤
    ENNReal.ofReal (1/(2*sqrt (2*π*n))) * ENNReal.ofReal (2*δ/c) := by
  let l := (-δ-d)/c
  let r := (δ-d)/c
  have ms : Measurable (@squares ι _) := by unfold squares;fun_prop
  have sets : {x : ι → ℝ | |d+c*squares x|≤δ} = squares ⁻¹' Icc l r := by
    ext x
    change |d+c*squares x|≤δ ↔ l≤squares x ∧ squares x≤r
    rw [abs_le,le_div_iff₀ hc,div_le_iff₀ hc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [sets,← Measure.map_apply ms measurableSet_Icc,squares_law (Nat.zero_lt_succ n) hcard,
      Nat.cast_succ]
  simpa only [show r-l=2*δ/c by dsimp [r,l];ring] using interval_bound hn l r

/-- Conditional integration over arbitrary outside variables. The offset is
allowed to carry all of their dependence, including all hidden weights. -/
theorem independent_offset_bound {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → ℝ) (hD : Measurable D)
    {n : ℕ} (hn : 0<n) (hcard : Fintype.card ι=2*(n+1)) (c δ : ℝ) (hc : 0<c) :
    ((reads ι).prod μ) {x | |D x.2+c*squares x.1|≤δ} ≤
      ENNReal.ofReal (1/(2*sqrt (2*π*n))) * ENNReal.ofReal (2*δ/c) := by
  let : IsProbabilityMeasure (reads ι) := (inferInstance : IsProbabilityMeasure (Measure.pi _))
  have meas : MeasurableSet {x : (ι → ℝ) × Ω | |D x.2+c*squares x.1|≤δ} := by
    unfold squares
    apply measurableSet_le _ measurable_const
    fun_prop
  rw [Measure.prod_apply_symm meas]
  calc _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (1/(2*sqrt (2*π*n))) * ENNReal.ofReal (2*δ/c) ∂μ :=
         lintegral_mono (fun ω => affine_bound hn hcard (D ω) c δ hc)
       _ = _ := by simp

end CircleFiniteWidth.ReLUErlang
