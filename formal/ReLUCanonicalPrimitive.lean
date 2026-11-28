module
public import ReLUMeshMark
public import ReLUFacePrimitive
import all ReLUMeshMark
import all ReLUGaussianFlux
import all ReLUFacePrimitive
import all KappaPathTrace
import all KappaPositive
import Mathlib.Tactic

/-! The finite-horizon canonical mark is an endpoint functional of the two
actual scalar characteristic paths. This identifies the quantity controlled
by physical path comparison with the Gaussian mark used in the coefficient. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleKink CircleKappa CircleKappaGate CircleKappaLargeGrid
open scoped Topology
namespace CircleFiniteWidth.ReLUGaussianFlux

def prefixLabel {N a b c C : ℝ} (f : PathFamily N a b c C) (T z : ℝ) :=
  ∫ t in (0:ℝ)..T, pathLabel f t z

def fluxCap (N a b c C t : ℝ) := |C*decay b t| *2 + |selfVelocity N a b c t| *4

theorem label_bound {N a b c C : ℝ} (f : PathFamily N a b c C) (z : ℝ) {t : ℝ} (ht : 0≤t) :
    |pathLabel f t z| ≤ fluxCap N a b c C t := by
  have tube := tube_on_finite f ht
  unfold pathLabel fluxLabel fluxCap
  apply (abs_add_le ..).trans
  rw [abs_mul (-(C*decay b t)),abs_neg,abs_mul (selfVelocity N a b c t)]
  apply add_le_add (mul_le_mul_of_nonneg_left (traces_abs tube z 1) (abs_nonneg _))
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [traces_abs tube z 1,traces_abs tube z 2])) (abs_nonneg _)

theorem prefix_primitive {N a b c C : ℝ} (f : PathFamily N a b c C) {T : ℝ} (ht : 0≤T) (z : ℝ) :
    prefixLabel f T z =
      (2*initGate z-1)*(∫ t in (0:ℝ)..T,leftV N a b c C t+selfVelocity N a b c t*initGate z) -
        (|f.xp z T|-|f.xm z T|)/2 := by
  let u := leftV N a b c C
  let s := selfVelocity N a b c
  let h := initGate z
  have hs : Continuous s := by unfold s selfVelocity decay;fun_prop
  have hu : Continuous u := cont_left _ _ _ _ _
  have H0 : h^2=h := by unfold h initGate;split <;> norm_num
  let F := fun t => projectedFace (u t) (s t) (f.gp t z+f.gm t z-2*h)
      (f.gp t z^2+f.gm t z^2-2*h^2)
  have idn (t : ℝ) : F t=pathLabel f t z := by
    dsimp [F,pathLabel,fluxLabel,traceDensity,projectedFace,u,leftV,s]
    rw [H0]
    unfold h
    ring
  have FC : Continuous (fluxCap N a b c C) := by unfold fluxCap selfVelocity decay;fun_prop
  have meas : Measurable (fun t => pathLabel f t z) := (pathLabel_meas f).comp (measurable_id.prodMk measurable_const)
  have iF : IntervalIntegrable F volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    simp_rw [show F=(fun t => pathLabel f t z) from funext idn]
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (FC.intervalIntegrable 0 T)).mono' meas.aestronglyMeasurable
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun _ hT => label_bound f z hT.1.le)
  have eqp (t g : ℝ) : normalVelocity (leftV N a b c C t) (rightV N a b c C t) g=u t+s t*g+0 := by
    unfold u s normalVelocity leftV rightV;ring
  have eqm (t g : ℝ) : normalVelocity (-(leftV N a b c C t)) (-(rightV N a b c C t)) g= -(u t+s t*g)+0 := by
    unfold u s normalVelocity leftV rightV;ring
  have expand (t : ℝ) : t∈uIcc 0 T → t≠0 → t∈Ioc 0 T := by
    rw [uIcc_of_le ht]; exact fun h n => ⟨lt_of_le_of_ne h.1 (Ne.symm n),h.2⟩
  have P := ReLUFacePrimitive.paired_primitive (E:=0) (h:=h) ht
    ((f.pos z).ac 0 T le_rfl ht) ((f.neg z).ac 0 T le_rfl ht) ((f.xp0 z).trans (f.xm0 z).symm)
    (g:=fun t => f.gp t z) (k:=fun t => f.gm t z) (u:=u) (s:=s) (by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 ((f.pos z).ode 0 T le_rfl ht),volume.ae_ne (0:ℝ)] with t sol ne hm
      obtain ⟨gate,d⟩ := sol (expand t hm ne)
      exact ⟨0,by simp,gate,d.congr_deriv (eqp _ _)⟩) (by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 ((f.neg z).ode 0 T le_rfl ht),volume.ae_ne (0:ℝ)] with t sol ne hm
      obtain ⟨gate,d⟩ := sol (expand t hm ne)
      exact ⟨0,by simp,gate,d.congr_deriv (eqm _ _)⟩)
    ((hu.add (hs.mul continuous_const)).intervalIntegrable _ _) iF
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at P
  change (∫ t in (0:ℝ)..T,F t)=_ at P
  simpa only [prefixLabel,idn,u,s,h] using P

open ReLUTubeMeasure CircleFiniteMesh

theorem prefixLabel_meas {N a b c C : ℝ} (f : PathFamily N a b c C) {T : ℝ} (ht : 0≤T) :
    Measurable (prefixLabel f T) := by
  change Measurable (fun z => ∫ t in (0:ℝ)..T, pathLabel f t z)
  simp_rw [intervalIntegral.integral_of_le ht]
  exact (pathLabel_meas f).stronglyMeasurable.integral_prod_left.measurable

private theorem prefix_joint {N a b c C T : ℝ} (f : PathFamily N a b c C) (ha : 0<a) (hb : 0<b) :
    Integrable (Function.uncurry (pathLabel f)) ((volume.restrict (Ioc 0 T)).prod volume) :=
  (pathLabel_integrable f ha hb).mono_measure (Measure.prod_mono (Measure.restrict_mono_set volume Ioc_subset_Ioi_self) le_rfl)

theorem prefixLabel_integrable {N a b c C : ℝ} (f : PathFamily N a b c C) (ha : 0<a) (hb : 0<b) {T : ℝ} (ht : 0≤T) :
    Integrable (prefixLabel f T) := by
  change Integrable (fun z => ∫ t in (0:ℝ)..T, pathLabel f t z)
  simp_rw [intervalIntegral.integral_of_le ht]
  exact (prefix_joint f ha hb).integral_prod_right

theorem prefixLabel_value {N a b c C : ℝ} (f : PathFamily N a b c C) (ha : 0<a) (hb : 0<b) {T : ℝ} (ht : 0≤T) :
    (∫ z, prefixLabel f T z) =
      ∫ t in (0:ℝ)..T, projected (C*decay b t) (selfVelocity N a b c t) (f.gp t) (f.gm t) := by
  change (∫ z, ∫ t in (0:ℝ)..T, pathLabel f t z)=_
  simp_rw [intervalIntegral.integral_of_le ht]
  rw [(integral_integral_swap (prefix_joint f ha hb)).symm]
  exact setIntegral_congr_fun measurableSet_Ioc (fun t h => fluxLabel_integral (tube_on_finite f h.1.le) _ _)

theorem prefix_mean_tendsto {N a b c C : ℝ} (f : PathFamily N a b c C) (ha : 0<a) (hb : 0<b) :
    Tendsto (fun T => ∫ z, prefixLabel f T z) atTop (𝓝 (∫ z, terminalLabel f z)) := by
  rw [terminalLabel_value f ha hb]
  apply (intervalIntegral_tendsto_integral_Ioi 0 (timeFlux_int f ha hb) (b:=id) tendsto_id).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT using (prefixLabel_value f ha hb hT).symm

theorem prefix_mark_tendsto {N a b c : ℝ} {C : Bool → ℝ} (f : (d : Bool) → PathFamily N a b c (C d))
    (ha : 0<a) (hb : 0<b) {τ : ℝ} (ht : 0<τ) :
    Tendsto (fun T : ℝ => density 0*(∫ p, markFlux τ (fun d => prefixLabel (f d) T) p ∂limitingMarks))
      atTop (𝓝 (density 0*(∫ p, markFlux τ (fun d => terminalLabel (f d)) p ∂limitingMarks))) := by
  rw [markFlux_integral (F:=fun d => terminalLabel (f d)) τ ht (fun _ => terminalLabel_meas _) (fun _ => terminalLabel_integrable _ ha hb)]
  apply (((prefix_mean_tendsto (f false) ha hb).add (prefix_mean_tendsto (f true) ha hb)).const_mul (τ^2/(2*π))).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT using
    (markFlux_integral (F:=fun d => prefixLabel (f d) T) τ ht (fun _ => prefixLabel_meas _ hT) (fun _ => prefixLabel_integrable _ ha hb hT)).symm

theorem mixed_prefix_limit {n : ℕ} {τ : ℝ} (ht : 0<τ) (p : MeshPaths n τ)
    (ha : 0<rate0 n τ) (hb : 0<rate1 n τ) :
    Tendsto (fun T : ℝ => (2+τ)/(π*π*rate0 n τ)*
      (∑ i, density 0*(∫ m, markFlux τ (fun o => prefixLabel (p i o) T) m ∂limitingMarks)))
      atTop (𝓝 (physicalCoefficient p)) := by
  rw [←mixed_terminal_coefficient ht p ha hb]
  exact (tendsto_finsetSum Finset.univ fun i _ => prefix_mark_tendsto (p i) ha hb ht).const_mul _

theorem constant_prefix_limit {n : ℕ} {τ : ℝ} (hn : 0<n) (ht : 0<τ)
    (p : CircleConstKappa.Mesh n τ) (ha : 0<rate0 n τ) (hb : 0<rate1 n τ) :
    Tendsto (fun T : ℝ => (CircleSpectrum.k0 τ/rate0 n τ)*n*
      (∑ i, density 0*(∫ m, markFlux τ (fun o => prefixLabel (p i o) T) m ∂limitingMarks)))
      atTop (𝓝 (CircleConstKappa.single n τ)) := by
  rw [←constant_terminal_coefficient hn ht p ha hb]
  exact (tendsto_finsetSum Finset.univ fun i _ => prefix_mark_tendsto (C:=fun _ => 0) (p i) ha hb ht).const_mul _

end CircleFiniteWidth.ReLUGaussianFlux
