module
public import ReLUTubeMeasure
public import SmoothExceptional
import all SmoothStaticTaylor
import all SmoothCoercivity
import Mathlib.Tactic

/-! Mean convergence of the normalized empirical measure on a Gaussian
normal strip, including jumps of the test at null thresholds. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real ProbabilityTheory CircleSmoothStatic
open scoped Topology
namespace CircleFiniteWidth.ReLUTubeMeasure

theorem integral_abs_le_rms {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (h : MemLp f 2 μ) : (∫ x, |f x| ∂μ) ≤ sqrt (∫ x, (f x)^2 ∂μ) := by
  have b := CircleSmoothExceptional.abs_restricted_mean h.abs (Set.univ : Set α)
  have nn := integral_nonneg (μ:=μ) (fun x => abs_nonneg (f x))
  have one : μ.real univ=1 := by simp [Measure.real]
  simpa only [setIntegral_univ,Pi.abs_apply,sq_abs,one,sqrt_one,mul_one,abs_of_nonneg nn] using b

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

def stripTest (e : ℝ) (F : Ω × ℝ → ℝ) (p : Ω × ℝ) := F (shrink e p)/e

theorem strip_L2 (F : Ω × ℝ → ℝ) (mf : Measurable F) (K : ℝ) (bk : ∀ p, |F p|≤K) (e : ℝ) :
    MemLp (stripTest e F) 2 (ν.prod normal) := by
  have mz : Measurable (shrink (Ω:=Ω) e) := measurable_fst.prodMk (measurable_snd.div_const _)
  have hi : MemLp (fun p => F (shrink e p)) 2 (ν.prod normal) :=
    MemLp.of_bound (mf.comp mz).aestronglyMeasurable K (ae_of_all _ (fun p => bk _))
  change MemLp (fun p => F (shrink e p)/e) 2 (ν.prod normal)
  simpa only [div_eq_mul_inv] using hi.mul_const e⁻¹

theorem empirical_strip_limit (F : Ω × ℝ → ℝ) (mf : Measurable F) (K : ℝ)
    (bk : ∀ p, |F p|≤K) (fi : Integrable F (ν.prod volume))
    (f2 : Integrable (fun p => (F p)^2) (ν.prod volume)) (e : ℕ → ℝ)
    (pos : ∀ᶠ L in atTop, 0<e L) (zero : Tendsto e atTop (𝓝 0))
    (many : Tendsto (fun L : ℕ => (L:ℝ)*e L) atTop atTop) :
    let a := density 0*(∫ p, F p ∂ν.prod volume)
    Tendsto (fun L : ℕ => ∫ z, |empirical (L:=L) (stripTest (e L) F) z-a|
      ∂draws (ν.prod normal) L) atTop (𝓝 0) := by
  let a := density 0*(∫ p, F p ∂ν.prod volume)
  let m := fun n => ∫ p, stripTest (e n) F p ∂ν.prod normal
  let C := density 0*(∫ p, (F p)^2 ∂ν.prod volume)
  have hm : Tendsto m atTop (𝓝 a) := by
    simpa only [m,stripTest,integral_div,a] using marked_mean_limit ν F mf K bk fi e pos zero
  have hs : Tendsto (fun L : ℕ => sqrt (C/((L:ℝ)*e L))) atTop (𝓝 0) := by
    simpa only [sqrt_zero] using (tendsto_const_nhds (x:=C) |>.div_atTop many).sqrt
  have htotal : Tendsto (fun L : ℕ => sqrt (C/((L:ℝ)*e L)) + |m L-a|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,add_zero] using hs.add (hm.sub_const a).abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htotal
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [pos,eventually_gt_atTop (0:ℕ)] with L he hl
  let X := empirical (L:=L) (stripTest (e L) F)
  let μ := draws (ν.prod normal) L
  have hx : MemLp X 2 μ := empirical_L2 (ν.prod normal) (strip_L2 ν F mf K bk (e L))
  have hd := hx.sub (memLp_const (μ:=μ) (m L))
  have va := marked_variance ν hl he F mf K bk f2
  have hb := (integral_abs_le_rms hd).trans (sqrt_le_sqrt va)
  have hI := ((hx.sub (memLp_const (μ:=μ) a)).integrable (by norm_num)).abs
  have hJ : Integrable (fun z => |X z-m L|) μ := (hd.integrable (by norm_num)).abs
  have mg := integral_mono hI (hJ.add (integrable_const |m L-a|)) (fun z => abs_sub_le (X z) (m L) a)
  change (∫ z, |X z-a| ∂μ) ≤ _
  apply mg.trans
  change (∫ z, |X z-m L|+|m L-a| ∂μ) ≤ _
  rw [integral_add hJ (integrable_const _),integral_const]
  simpa using add_le_add_right hb |m L-a|

def physicalScale (L : ℕ) := (sqrt (2*(L:ℝ)))⁻¹

theorem scale_limits : (∀ᶠ L in atTop, 0<physicalScale L) ∧
    Tendsto physicalScale atTop (𝓝 0) ∧
    Tendsto (fun L : ℕ => (L:ℝ)*physicalScale L) atTop atTop := by
  have inf : Tendsto (fun L : ℕ => 2*(L:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hs := tendsto_sqrt_atTop.comp inf
  refine ⟨(eventually_gt_atTop (0:ℕ)).mono (fun L hl => by dsimp [physicalScale]; positivity),
    tendsto_inv_atTop_zero.comp hs,?_⟩
  have lim := hs.atTop_mul_const (by norm_num : (0:ℝ)<1/2)
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with L hl
  change sqrt (2*(L:ℝ))*(1/2) = (L:ℝ)*(sqrt (2*(L:ℝ)))⁻¹
  have hp : 0<2*(L:ℝ) := by positivity
  field_simp
  nlinarith [sq_sqrt hp.le]

end CircleFiniteWidth.ReLUTubeMeasure
