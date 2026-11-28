module
public import ReLUPhysicalMarks
public import MeshPhysical
public import KappaConstLimit
import all ReLUTubeMeasure
import all KappaGateEnvelope
import all ClarkeKink
import all KappaPositive
import all KappaPathTrace
import all KappaLargeGrid
import Mathlib.Tactic

/-! Exact marked Gaussian normalization of a projected ReLU face at physical
total width. The readout and tangent are independent standard Gaussians. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Real CircleKappaGate
open scoped Topology
namespace CircleFiniteWidth.ReLUGaussianFlux
open ReLUTubeMeasure

def byTangent {α : Type*} (f : Bool → α) (v : ℝ) := if 0<v then f true else f false

/-- F is the sum of the signed contributions from the two sign branches.
There are half as many independent pairs as physical neurons. -/
def markFlux (τ : ℝ) (F : Bool → ℝ → ℝ) (p : Marks) :=
  (τ*p.1.1^2/2)*byTangent F p.1.2 (p.2/(τ*|p.1.1|))

theorem normal_abs_third :
    (∫ a : ℝ, |a|^3 ∂normal) = 4/sqrt (2*π) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,mul_assoc]
  rw [integral_const_mul]
  rw [show (fun a : ℝ => exp (-a^2/2)*|a|^3) = (fun a : ℝ => |a|^3*exp (-(|a|^2)/2)) by
        funext a;rw [sq_abs,mul_comm],integral_comp_abs (f:=fun x : ℝ => x^3*exp (-(x^2)/2)),CircleKink.gaussian_half_third]
  ring

private theorem byTangent_int (f : Bool → ℝ) : Integrable (byTangent f) normal := by
  apply (integrable_const (max |f false| |f true|)).mono'
    ((Measurable.ite measurableSet_Ioi measurable_const measurable_const : Measurable (byTangent f)).aestronglyMeasurable)
  exact ae_of_all _ (fun v => by split <;> simp only [Real.norm_eq_abs] <;> simp)

private theorem orientation_mean (f : Bool → ℝ) :
    (∫ v, byTangent f v ∂normal)=(f false+f true)/2 := by
  have m : MeasurePreserving (fun v : ℝ => -v) normal normal :=
    ⟨measurable_neg,by simpa only [neg_zero] using gaussianReal_map_neg (μ:=0) (v:=1)⟩
  have ia := byTangent_int f
  have eq := m.integral_comp (Homeomorph.neg ℝ).measurableEmbedding (byTangent f)
  have zeroNull := nullSingletonClass_gaussianReal (μ:=0) (by norm_num : (1:NNReal)≠0)
  have nz : ∀ᵐ v ∂normal, v≠0 := by rw [ae_iff];simp
  have both : (fun v : ℝ => byTangent f v+byTangent f (-v)) =ᵐ[normal] (fun _ => f false+f true) := by
    filter_upwards [nz] with v hv
    rcases lt_or_gt_of_ne hv with h|h
    · simp [byTangent,h.not_gt,h]
    · simp [byTangent,h,not_lt_of_ge h.le,add_comm]
  have h := integral_congr_ae both
  have ib : Integrable (fun x => byTangent f (-x)) normal := (m.integrable_comp ia.aestronglyMeasurable).2 ia
  rw [integral_add ia ib,eq,integral_const] at h
  simp [Measure.real] at h
  linarith

private theorem flux_meas (τ : ℝ) {F : Bool → ℝ → ℝ} (h : ∀ d, Measurable (F d)) :
    Measurable (markFlux τ F) := by
  let z : Marks → ℝ := fun p => p.2/(τ*|p.1.1|)
  have mz : Measurable z := by unfold z;fun_prop
  have alt : Measurable (fun p : Marks => byTangent F p.1.2 (z p)) := by
    change Measurable (fun p : Marks => (if 0<p.1.2 then F true else F false) (z p))
    simp only [ite_apply]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst))
      ((h true).comp mz) ((h false).comp mz)
  exact (by fun_prop : Measurable (fun p : Marks => τ*p.1.1^2/2)).mul alt

private theorem cubic_integrable : Integrable (fun a : ℝ => |a|^3) normal := by
  exact (memLp_id_gaussianReal' (μ:=0) (v:=1) (3:ENNReal) (by simp)).integrable_norm_pow'

private theorem slice (τ : ℝ) (ht : 0<τ) (F : Bool → ℝ → ℝ) (a b : ℝ) :
    (∫ w, markFlux τ F ((a,b),w)) = τ^2*|a|^3/2*(∫ w, byTangent F b w) := by
  change (∫ w : ℝ, (τ*a^2/2)*byTangent F b (w/(τ*|a|)))=_
  rw [integral_const_mul,Measure.integral_comp_div,smul_eq_mul,abs_mul,abs_abs,abs_of_pos ht]
  rw [pow_succ |a| 2,sq_abs]
  ring

private theorem abs_slice (τ : ℝ) (ht : 0<τ) (F : Bool → ℝ → ℝ) (a b : ℝ) :
    (∫ w, ‖markFlux τ F ((a,b),w)‖) =
      τ^2*|a|^3/2 * byTangent (fun d => ∫ w, ‖F d w‖) b := by
  let A (d : Bool) (w : ℝ) := ‖F d w‖
  have eq : (fun w => ‖markFlux τ F ((a,b),w)‖) = (fun w => markFlux τ A ((a,b),w)) := by
    ext w
    unfold markFlux byTangent
    split <;> simp [A,abs_of_pos ht]
  rw [eq,slice τ ht]
  congr 1
  unfold byTangent
  split <;> rfl

theorem integrable_markFlux (τ : ℝ) (ht : 0<τ) {F : Bool → ℝ → ℝ}
    (meas : ∀ d, Measurable (F d)) (int : ∀ d, Integrable (F d)) :
    Integrable (markFlux τ F) limitingMarks := by
  apply (integrable_prod_iff (flux_meas τ meas).aestronglyMeasurable).2
  constructor
  · exact ae_of_all _ (fun ⟨a,b⟩ => by
      by_cases h : a=0
      · subst a;simp [markFlux]
      have hF : Integrable (byTangent F b) := by unfold byTangent;split <;> apply int
      change Integrable (fun w : ℝ => τ*a^2/2*byTangent F b (w/(τ*|a|)))
      exact ((integrable_comp_div_iff _ (mul_ne_zero ht.ne' (abs_ne_zero.mpr h))).2 hF).const_mul _)
  · simp_rw [abs_slice τ ht F]
    let f (a : ℝ) := τ^2*|a|^3/2
    let h (b : ℝ) := byTangent (fun d => ∫ w, ‖F d w‖) b
    have i1 : Integrable f normal := (cubic_integrable.const_mul _).div_const _
    have i2 : Integrable h normal := byTangent_int _
    exact i1.mul_prod i2

/-- Each tangent orientation carries τ²/(2π). The two Jacobian factors are
the normal dilation τ|a| and the hidden-kernel magnitude τ a². -/
theorem markFlux_integral (τ : ℝ) (ht : 0<τ) {F : Bool → ℝ → ℝ}
    (meas : ∀ d, Measurable (F d)) (int : ∀ d, Integrable (F d)) :
    density 0*(∫ p, markFlux τ F p ∂limitingMarks)=
      τ^2/(2*π)*((∫ z, F false z)+(∫ z, F true z)) := by
  rw [integral_prod _ (integrable_markFlux τ ht meas int)]
  simp_rw [slice τ ht F]
  let h (d : Bool) := ∫ w, F d w
  have eq (v : ℝ) : (∫ w, byTangent F v w)=byTangent h v := by unfold byTangent;split <;> rfl
  simp_rw [eq]
  rw [integral_prod_mul (μ:=normal) (ν:=normal) (fun a : ℝ => τ^2*|a|^3/2) (byTangent h),orientation_mean,integral_div,integral_const_mul,normal_abs_third]
  simp only [density,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,neg_zero,zero_div,exp_zero,h]
  have pos : 0 < sqrt (2*π) := by positivity
  field_simp
  ring_nf
  rw [sq_sqrt (by positivity : 0≤π*2)]
  ring

open CircleKappa CircleKappaLargeGrid CircleFiniteMesh

/-- Interchanging the signs of the two neurons does not change a pair sum.
The assignment of the positive characteristic can therefore use the
sampled sign of the initial readout. -/
theorem signed_branches (a v : ℝ) (P M : ℝ → ℝ) :
    ((if 0<a then P else M) v+(if 0<a then M else P) v)=P v+M v := by
  by_cases ha : 0<a <;> simp [ha,add_comm]

def fluxLabel (U s : ℝ) (gp gm : ℝ → ℝ) (v : ℝ) :=
  -U*traceDensity 1 gp gm v + s*(traceDensity 1 gp gm v-traceDensity 2 gp gm v)

theorem fluxLabel_measurable {W : ℝ} {gp gm : ℝ → ℝ} (tube : Tube W gp gm) (U s : ℝ) :
    Measurable (fluxLabel U s gp gm) :=
  (measurable_const.mul (measurable_density tube 1)).add
    (measurable_const.mul ((measurable_density tube 1).sub (measurable_density tube 2)))

theorem fluxLabel_integrable {W : ℝ} {gp gm : ℝ → ℝ} (tube : Tube W gp gm) (U s : ℝ) :
    Integrable (fluxLabel U s gp gm) := by
  have I₁ := (density_envelope (p:=1) tube (by decide)).1
  have I₂ := (density_envelope (p:=2) tube (by decide)).1
  exact (I₁.const_mul _).add ((I₁.sub I₂).const_mul _)

theorem fluxLabel_integral {W : ℝ} {gp gm : ℝ → ℝ} (tube : Tube W gp gm) (U s : ℝ) :
    (∫ v, fluxLabel U s gp gm v) = projected U s gp gm := by
  have I₁ := (density_envelope (p:=1) tube (by decide)).1
  have I₂ := (density_envelope (p:=2) tube (by decide)).1
  unfold fluxLabel projected D
  have IJ : Integrable (fun v => s*(traceDensity 1 gp gm v-traceDensity 2 gp gm v)) := (I₁.sub I₂).const_mul _
  rw [integral_add (I₁.const_mul (-U)) IJ,integral_const_mul,integral_const_mul,integral_sub I₁ I₂]

/-- A finite-horizon spatial tube follows from the ODE without any
ordering of the two decay rates. This covers the resonant three-node grid. -/
theorem tube_on_finite {N a b c C t : ℝ} (f : PathFamily N a b c C) (ht : 0≤t) :
    Tube (∫ u in (0:ℝ)..t, |leftV N a b c C u|+|rightV N a b c C u|) (f.gp t) (f.gm t) := by
  let l := leftV N a b c C
  let r := rightV N a b c C
  let V := fun u => |l u|+|r u|
  have nn (u : ℝ) : 0≤V u := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hc : Continuous V := (cont_left _ _ _ _ _).abs.add (cont_right _ _ _ _ _).abs
  refine tube_of_paths (V:=V) ht (intervalIntegral.integral_nonneg ht (fun u _ => nn u))
    f.xp f.xm f.xp0 f.xm0 (fun z => (f.pos z).ac 0 t le_rfl ht)
    (fun z => (f.neg z).ac 0 t le_rfl ht) (hc.intervalIntegrable _ _) le_rfl ?_ ?_
    (f.gp_meas.comp (measurable_const.prodMk measurable_id))
    (f.gm_meas.comp (measurable_const.prodMk measurable_id))
    (fun z => ⟨(f.gp_gate t ht z).1,(f.gp_gate t ht z).2.1⟩)
    (fun z => ⟨(f.gm_gate t ht z).1,(f.gm_gate t ht z).2.1⟩)
    (fun z => (f.gp_gate t ht z).2.2) (fun z => (f.gm_gate t ht z).2.2)
  · intro z
    rw [←restrict_Ioc_eq_restrict_Icc]
    filter_upwards [(f.pos z).ode 0 t le_rfl ht] with u hu
    rw [hu.2.deriv]
    exact vel_bound (le_add_of_nonneg_right (abs_nonneg (r u)))
      (le_add_of_nonneg_left (abs_nonneg (l u))) ⟨hu.1.1,hu.1.2.1⟩
  · intro z
    rw [←restrict_Ioc_eq_restrict_Icc]
    filter_upwards [(f.neg z).ode 0 t le_rfl ht] with u hu
    rw [hu.2.deriv]
    apply vel_bound (V:=V u) _ _ ⟨hu.1.1,hu.1.2.1⟩
    · rw [abs_neg]; exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [abs_neg]; exact le_add_of_nonneg_left (abs_nonneg _)

def mixedLabel {n : ℕ} {τ : ℝ} (p : MeshPaths n τ) (i : Fin n) (t : ℝ) (o : Bool) :=
  fluxLabel (speed n i o*decay (rate1 n τ) t) (selfVelocity n (rate0 n τ) (rate1 n τ) (cos (angle n i)) t)
    ((p i o).gp t) ((p i o).gm t)

/-- Evaluation of the full readout/tangent/normal Gaussian mark integral
for the actual pair of projected fractional-gate histories at a node. -/
theorem mixed_node {n : ℕ} {τ : ℝ} (ht : 0<τ) (p : MeshPaths n τ) (i : Fin n) {t : ℝ} (h : 0≤t) :
    density 0*(∫ m, markFlux τ (mixedLabel p i t) m ∂limitingMarks) =
      τ^2/(2*π)*(nodeFlux p i false t+nodeFlux p i true t) := by
  have hw := fun o => tube_on_finite (p i o) h
  rw [markFlux_integral (F:=mixedLabel p i t) τ ht (fun o => fluxLabel_measurable (hw o) _ _)
    (fun o => fluxLabel_integrable (hw o) _ _)]
  simp only [mixedLabel,fluxLabel_integral (hw false),fluxLabel_integral (hw true),nodeFlux]

end CircleFiniteWidth.ReLUGaussianFlux
