module
public import ReLUFaceObserved
public import ReLUFluxTransfer
public import ReLUGridExpansion
import all ReLUFaceObserved
import all ReLUFaceSamples
import all ReLUGridExpansion
import all ReLUCutoff
import all ReLUPhysicalMarks
import all KappaPathTrace
import all KappaGateEnvelope
import all KappaLargeGrid
import all KappaPositive
import all CircleTangentDrift
import Mathlib.Tactic

/-! Joint measurability and a finite Gaussian strip envelope for the observed
physical score, uniform in every compatible choice of sliding gates. -/
@[expose] public section
noncomputable section
open Filter Real Set MeasureTheory CircleFlowPath CircleTangentDrift CircleFiniteMesh
open CircleKink CircleKappa CircleKappaGate CircleKappaLargeGrid
open scoped Topology
namespace CircleFiniteWidth.ReLUObservedBounds
open ReLUTubeMeasure ReLUExperiment ReLUFaceObserved ReLUFaceSamples ReLUCutoff
open ReLUMirroredLocalization ReLUUniformTracking ReLUTargetModes ReLUBulkExpectation

theorem integrand_measurable {N L : ℕ} (i : Fin N) (β : ℝ) (q : Bool)
    {g : Sample L → ℝ → Fin N → Fin (L+L) → ℝ} (mg : Measurable (Function.uncurry g)) (j : Fin L) :
    Measurable (fun p : Sample L × ℝ => integrand i β q (g p.1) p.1 j p.2) := by
  let p := fun x : Sample L × ℝ => mark (angle N i) x.1 j
  have mz : Measurable (fun a : Sample L × ℝ => a.1 j) := (measurable_pi_apply j).comp measurable_fst
  have mp : Measurable p := (measurable_fst.prodMk (measurable_snd.div_const (physicalScale L))).comp
    ((faceChart (angle N i)).measurable.comp mz)
  have ml (d : Bool) : Measurable (fun a : Sample L × ℝ => left N β q i d a.2) :=
    (cont_left ..).measurable.comp measurable_snd
  have mu : Measurable (fun a : Sample L × ℝ => left N β q i (decide (0<(p a).1.2)) a.2) := by
    convert (ml true).ite (measurableSet_lt measurable_const (measurable_snd.comp (measurable_fst.comp mp))) (ml false) using 1
    funext a
    change left N β q i (decide (0<(p a).1.2)) a.2 = if 0<(p a).1.2 then _ else _
    by_cases h : 0<(p a).1.2 <;> simp only [h,decide_true,decide_false,ite_true,ite_false]
  have ms : Measurable (fun a : Sample L × ℝ => self N β q i a.2) := by unfold self selfVelocity decay;fun_prop
  have mh : Measurable (fun a => initGate (p a).2) := init_measurable.comp (measurable_snd.comp mp)
  have me (k : Fin (L+L)) : Measurable (fun a : Sample L × ℝ => g a.1 a.2 i k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply i).comp mg)
  exact (((ms.div_const 2).sub mu).mul (((me _).add (me _)).sub (mh.const_mul 2))).sub
    (ms.mul ((((me _).pow_const 2).add ((me _).pow_const 2)).sub ((mh.pow_const 2).const_mul 2)))

theorem weightedScore_measurable {N L : ℕ} (i : Fin N) (β : ℝ) (q : Bool) {T : ℝ} (ht : 0≤T)
    {g : Sample L → ℝ → Fin N → Fin (L+L) → ℝ} (mg : Measurable (Function.uncurry g)) (j : Fin L) :
    Measurable (fun z => weightedScore i β q T (g z) z j) := by
  have m := (integrand_measurable i β q mg j).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 T))
  simp only [weightedScore,score,intervalIntegral.integral_of_le ht]
  apply Measurable.mul _ m.measurable
  fun_prop

def envelope {N : ℕ} (i : Fin N) (β : ℝ) (q : Bool) (t : ℝ) :=
  2*(|self N β q i t|/2+(|left N β q i false t|+|left N β q i true t|))+2*|self N β q i t|

theorem envelope_cont {N : ℕ} (i : Fin N) (β : ℝ) (q : Bool) : Continuous (envelope i β q) := by
  unfold envelope
  have cu (d : Bool) : Continuous (left N β q i d) := cont_left ..
  have cs : Continuous (self N β q i) := by unfold self selfVelocity decay;fun_prop
  fun_prop (disch := first | exact cu _ | exact cs)

def factor {N : ℕ} (i : Fin N) (β : ℝ) (q : Bool) (T : ℝ) :=
  SmoothBias.rate q/2*(∫ t in Ioc 0 T,envelope i β q t)

theorem factor_nonneg {N : ℕ} (i : Fin N) (β : ℝ) (q : Bool) (T : ℝ) :
    0≤factor i β q T := mul_nonneg (by have := SmoothBias.rate_pos q; positivity)
      (integral_nonneg fun t => by unfold envelope;positivity)

theorem weightedScore_bound {N L : ℕ} (i : Fin N) (β : ℝ) (q : Bool) {T : ℝ} (ht : 0≤T)
    {g : ℝ → Fin N → Fin (L+L) → ℝ} (mg : Measurable g) (z : Sample L) (j : Fin L)
    (range : ∀ᵐ t ∂volume.restrict (Ioc 0 T),∀ i j,g t i j∈Icc (0:ℝ) 1) :
    |weightedScore i β q T g z j| ≤ factor i β q T*(z j).1^2 := by
  let f := integrand i β q g z j
  have fi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 (integrand_integrable i β q g z j ht mg range)
  have ei := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 ((envelope_cont i β q).intervalIntegrable (μ:=volume) 0 T)
  have bound : ∀ᵐ t ∂volume.restrict (Ioc 0 T), |f t|≤envelope i β q t := by
    filter_upwards [range] with t h
    let d := decide (0<(mark (angle N i) z j).1.2)
    let s := self N β q i t
    have b : |f t|≤2*(|s|/2+|left N β q i d t|)+2*|s| := by
      apply flux_bound (h _ _) (h _ _)
      unfold initGate;split <;> norm_num
    apply b.trans
    unfold envelope
    cases d <;> dsimp only [s] <;> linarith only [abs_nonneg (left N β q i true t),abs_nonneg (left N β q i false t)]
  have F := abs_integral_le_integral_abs (f:=f) (μ:=volume.restrict (Ioc 0 T))
  have A : 0≤SmoothBias.rate q*(z j).1^2/2 := by have := SmoothBias.rate_pos q; positivity
  rw [weightedScore,abs_mul,abs_of_nonneg A,score,intervalIntegral.integral_of_le ht]
  exact (mul_le_mul_of_nonneg_left (F.trans (integral_mono_ae fi.abs ei bound)) A).trans_eq (by unfold factor;ring)

def wide (C : ℝ) : Set Marks := {p | |p.2|≤2*C*markWeight p.1}
def cylinder (C : ℝ) := (wide C).indicator (fun p : Marks => markWeight p.1^2)

theorem wide_meas (C : ℝ) : MeasurableSet (wide C) := measurableSet_le measurable_snd.abs (by unfold markWeight;fun_prop)
theorem cylinder_meas (C : ℝ) : Measurable (cylinder C) :=
  (show Measurable (fun p : Marks => markWeight p.1^2) by unfold markWeight;fun_prop).indicator (wide_meas C)
theorem cylinder_nonneg (C : ℝ) (p : Marks) : 0≤cylinder C p := indicator_nonneg (fun _ _ => sq_nonneg _) _
theorem cylinder_integrable {C : ℝ} (hC : 0≤C) : Integrable (cylinder C) limitingMarks := by
  apply (integrable_prod_iff (cylinder_meas C).aestronglyMeasurable).2
  have eq (u : ℝ × ℝ) : (fun v => cylinder C (u,v)) = (Icc (-(2*C*markWeight u)) (2*C*markWeight u)).indicator (fun _ : ℝ => markWeight u^2) := by
    funext v; simp [cylinder,wide,Set.indicator,abs_le]
  refine ⟨ae_of_all _ (fun u => (eq u) ▸ (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const isCompact_Icc.measure_ne_top)),?_⟩
  have id (u : ℝ×ℝ) : (∫ v : ℝ, ‖cylinder C (u,v)‖) = 4*C*(markWeight u)^3 := by
    have hp : 0≤2*C*markWeight u := by unfold markWeight; positivity
    simp only [Real.norm_eq_abs,abs_of_nonneg (cylinder_nonneg _ _)]
    rw [eq u,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,volume_real_Icc_of_le (neg_le_self hp)]
    ring
  simp_rw [id]
  exact (markWeight_moment 3).const_mul _

theorem wide_of_marked {N L : ℕ} (i : Fin N) (z : Sample L) (j : Fin L) {C : ℝ} (hC : 0≤C)
    (small : C*physicalScale L≤1/2)
    (mem : i∈marked (circleInput N) (C*physicalScale L) (z j)) : mark (angle N i) z j∈wide C := by
  let p := mark (angle N i) z j
  have ee : 0<physicalScale L := by have : 0<L := (Nat.zero_le j.val).trans_lt j.isLt;unfold physicalScale;positivity
  have ne := particle_initial z j false
  simp only [Bool.false_eq_true,↓reduceIte,Prod.eta] at ne
  rw [←ne,ReLUGridExpansion.mem_marked,(mark_geometry i z j false (p:=p) rfl).2.2.1,marked_length i z j false (p:=p) rfl,
    abs_mul,abs_of_pos ee,mul_comm C,mul_assoc,mul_le_mul_iff_right₀ ee] at mem
  have bound : sqrt (p.1.1^2+p.1.2^2+(physicalScale L*p.2)^2) ≤ markWeight p.1+|physicalScale L*p.2| := by
    apply sqrt_le_iff.mpr
    unfold markWeight
    refine ⟨by positivity,?_⟩
    nlinarith only [sq_abs p.1.1,sq_abs p.1.2,sq_abs (physicalScale L*p.2),abs_nonneg p.1.1,abs_nonneg p.1.2,
      abs_nonneg (physicalScale L*p.2),mul_nonneg (abs_nonneg p.1.1) (abs_nonneg p.1.2),
      mul_nonneg (abs_nonneg p.1.1) (abs_nonneg (physicalScale L*p.2)),mul_nonneg (abs_nonneg p.1.2) (abs_nonneg (physicalScale L*p.2))]
  have b := mul_le_mul_of_nonneg_left bound hC
  rw [abs_mul,abs_of_pos ee] at b
  change |p.2|≤2*C*markWeight p.1
  nlinarith only [mem,b,mul_le_mul_of_nonneg_right small (abs_nonneg p.2)]

end CircleFiniteWidth.ReLUObservedBounds
