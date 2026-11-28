module
public import ReLUPreReleaseSample
public import ReLUGridExpansion
public import ReLUPreRelease
public import ReLUFluxTransfer
import all ReLUFaceSamples
import all ReLUGridExpansion
import all ReLUCutoff
import all ReLUPreRelease
import all CircleEscape
import all MirrorParity
import Mathlib.Tactic

/-! Exact singleton selection on a conditioned marked particle, and an
integrable Gaussian times Lebesgue majorant for all large widths. -/
@[expose] public section
noncomputable section
open Filter Real Set MeasureTheory CircleFlowPath CircleTangentDrift CircleFiniteMesh
open scoped Topology
namespace CircleFiniteWidth.ReLUPreReleaseStrip
open ReLUExperiment ReLUMirroredLocalization ReLUFaceSamples ReLUTubeMeasure ReLUPreReleaseSample
open ReLUBulkExpectation ReLUPreReleaseFaces ReLUCutoff

theorem target_eq : ReLUPreRelease.target=y := by
  funext i
  simp only [ReLUPreRelease.target,ReLUTargetModes.target,y,one_mul]
  rfl

def C := radiusFactor y

theorem C_pos : 0<C := by
  have hc := contraction_pos (by decide : 0<3)
  have hr : 0≤ initialSize y := norm_nonneg _
  unfold C radiusFactor;positivity

theorem radial_scale (L : ℕ) : radius ReLUPreRelease.target L=C*physicalScale L := by
  rw [target_eq]
  simp [radius,C,physicalScale,Nat.cast_add,two_mul,div_eq_mul_inv]

def radius0 (p : ℝ×ℝ) := C*sqrt (p.1^2+p.2^2)
def inside : Set Marks := {p | |p.2|≤radius0 p.1}
def wide : Set Marks := {p | |p.2|≤2*C*markWeight p.1}
def weight (p : Marks) := (1/4:ℝ)*p.1.1^2
def major (p : Marks) := wide.indicator (fun q : Marks => markWeight q.1^2) p

theorem weighted_even (p : Marks) : inside.indicator weight (reflectMark p)=inside.indicator weight p := by
  change (if |p.2|≤C*sqrt (p.1.1^2+(-p.1.2)^2) then _ else _) = _
  simp only [neg_sq]
  rfl

theorem boundary_null : ∀ᵐ p : Marks ∂limitingMarks, |p.2|≠radius0 p.1 := by
  apply (Measure.ae_prod_iff_ae_ae _).2
  · filter_upwards with v
    filter_upwards [volume.ae_ne (radius0 v),volume.ae_ne (-radius0 v)] with s e f
    rcases le_total 0 s with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; intro eq;exact f (by linarith)
  · exact (measurableSet_eq_fun measurable_snd.abs (by unfold radius0;fun_prop)).compl

theorem mem_here {L : ℕ} (i : Fin 3) (z : Sample L) (j : Fin L) {p : Marks}
    (eq : mark (angle 3 i) z j=p) :
    i∈marked (circleInput 3) (radius ReLUPreRelease.target L) (z j) ↔
    |p.2|≤C*sqrt (p.1.1^2+p.1.2^2+(physicalScale L*p.2)^2) := by
  have ee : 0<physicalScale L := by have : 0<L := (Nat.zero_le j.val).trans_lt j.isLt;unfold physicalScale;positivity
  have ne := particle_initial z j false
  simp only [Bool.false_eq_true,↓reduceIte,Prod.eta] at ne
  rw [←ne,ReLUGridExpansion.mem_marked,(mark_geometry i z j false eq).2.2.1,marked_length i z j false eq,
    radial_scale,abs_mul,abs_of_pos ee,mul_comm C,mul_assoc,mul_le_mul_iff_right₀ ee]

/-- The singleton flag of the physical finite sample stabilizes, including
the exclusion of each other site in its actual angular grid. -/
theorem singleton_eventually (i : Fin 3) (w : ℕ→ℕ) (hw : Tendsto w atTop atTop)
    (z : (k : ℕ)→Sample (w k)) (j : (k : ℕ)→Fin (w k)) {p : Marks}
    (eq : ∀ k,mark (angle 3 i) (z k) (j k)=p)
    (hb : p.1.2≠0) (edge : |p.2|≠radius0 p.1) :
    ∀ᶠ k in atTop, (marked (circleInput 3) (radius ReLUPreRelease.target (w k)) (z k (j k))={i} ↔ p∈inside) := by
  have rho : Tendsto (fun k => radius ReLUPreRelease.target (w k)) atTop (𝓝 0) := by
    simp only [radial_scale]
    simpa only [Function.comp_apply,mul_zero] using (scale_limits.2.1.comp hw).const_mul C
  have other := other_nodes (by decide : Odd 3) i w hw z j eq hb _ rho false
  have rl := (marked_length_limit w hw p).const_mul C
  have own : ∀ᶠ k in atTop, i∈marked (circleInput 3) (radius ReLUPreRelease.target (w k)) (z k (j k)) ↔ p∈inside := by
    rcases lt_or_gt_of_ne edge with h|h
    · filter_upwards [rl.eventually_const_lt h] with k hk
      exact iff_of_true ((mem_here i _ _ (eq k)).2 hk.le) h.le
    · filter_upwards [rl.eventually_lt_const h] with k hk
      exact iff_of_false (fun hf => hk.not_ge ((mem_here i _ _ (eq k)).1 hf)) h.not_ge
  filter_upwards [other,own] with k outside own
  refine ⟨fun h => own.mp (by simp [h]), fun h => ?_⟩
  apply Finset.ext;intro l
  by_cases hl : l=i
  · subst l;simpa using own.mpr h
  · have ne := particle_initial (z k) (j k) false
    simp only [Bool.false_eq_true,↓reduceIte,Prod.eta] at ne
    rw [←ne,ReLUGridExpansion.mem_marked]
    have drop := (le_max_left _ _).trans_lt (outside l hl)
    simp [hl,not_le.mpr drop]

private theorem Wnn (v : ℝ×ℝ) : 0≤ markWeight v := by unfold markWeight; positivity

theorem root_le (p : Marks) (e : ℝ) :
    sqrt (p.1.1^2+p.1.2^2+(e*p.2)^2) ≤ markWeight p.1+|e*p.2| := by
  apply sqrt_le_iff.mpr
  refine ⟨add_nonneg (Wnn _) (abs_nonneg _),?_⟩
  unfold markWeight
  nlinarith only [sq_abs p.1.1, sq_abs p.1.2,sq_abs (e*p.2),abs_nonneg p.1.1,abs_nonneg p.1.2,
    abs_nonneg (e*p.2),mul_nonneg (abs_nonneg p.1.1) (abs_nonneg p.1.2),
    mul_nonneg (abs_nonneg p.1.1) (abs_nonneg (e*p.2)),mul_nonneg (abs_nonneg p.1.2) (abs_nonneg (e*p.2))]

theorem wide_of_mem {L : ℕ} (i : Fin 3) (z : Sample L) (j : Fin L)
    (small : C*physicalScale L≤1/2)
    (mem : i∈marked (circleInput 3) (radius ReLUPreRelease.target L) (z j)) :
    mark (angle 3 i) z j∈wide := by
  let p := mark (angle 3 i) z j
  have h := (mem_here i z j (p:=p) rfl).mp mem
  have u := mul_le_mul_of_nonneg_left (root_le p (physicalScale L)) C_pos.le
  have e : 0≤physicalScale L := by unfold physicalScale; positivity
  rw [abs_mul,abs_of_nonneg e] at u
  change |p.2|≤2*C*markWeight p.1
  nlinarith only [h,u,mul_le_mul_of_nonneg_right small (abs_nonneg p.2)]

theorem inside_wide : inside⊆wide := by
  intro p hp
  have rt := root_le p 0
  simp only [zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,abs_zero] at rt
  exact (show |p.2|≤radius0 p.1 from hp).trans
    (by dsimp [radius0]; nlinarith only [mul_le_mul_of_nonneg_left rt C_pos.le,mul_nonneg C_pos.le (Wnn p.1)])

theorem mWide : MeasurableSet wide := measurableSet_le measurable_snd.abs (by unfold markWeight;fun_prop)
theorem mInside : MeasurableSet inside := measurableSet_le measurable_snd.abs (by unfold radius0;fun_prop)
theorem mMajor : Measurable major := (show Measurable (fun q : Marks => markWeight q.1^2) by unfold markWeight;fun_prop).indicator mWide

theorem major_integrable : Integrable major limitingMarks := by
  apply (integrable_prod_iff mMajor.aestronglyMeasurable).2
  have eq (u : ℝ × ℝ) : (fun v => major (u,v)) = (Icc (-(2*C*markWeight u)) (2*C*markWeight u)).indicator (fun _ : ℝ => markWeight u^2) := by
    funext v; simp [major,wide,Set.indicator,abs_le]
  refine ⟨ae_of_all _ (fun u => (eq u) ▸ (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const isCompact_Icc.measure_ne_top)),?_⟩
  have id (u : ℝ×ℝ) : (∫ v : ℝ, ‖major (u,v)‖) = 4*C*(markWeight u)^3 := by
    have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) C_pos.le) (Wnn u)
    have nn (v : ℝ) : 0 ≤ major (u,v) := indicator_nonneg (fun _ _ => sq_nonneg _) _
    simp only [Real.norm_eq_abs,abs_of_nonneg (nn _)]
    rw [eq u,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
      volume_real_Icc_of_le (neg_le_self hp)]
    ring
  simp_rw [id]
  exact (markWeight_moment 3).const_mul _

end CircleFiniteWidth.ReLUPreReleaseStrip
