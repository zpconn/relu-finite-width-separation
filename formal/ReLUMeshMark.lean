module
public import ReLUGaussianFlux
import all ReLUGaussianFlux
import all KappaPositive
import all KappaPathTrace
import all KappaGateEnvelope
import all MeshPhysical
import Mathlib.Tactic

/-! Fubini conversion for the genuinely time-integrated normal-coordinate
mark. The decay rates need only be positive, in either order. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleKappa CircleKappaGate CircleKappaLargeGrid CircleFiniteMesh
namespace CircleFiniteWidth.ReLUGaussianFlux
open ReLUTubeMeasure

def pathLabel {N a b c C : ℝ} (f : PathFamily N a b c C) (t z : ℝ) :=
  fluxLabel (C*decay b t) (selfVelocity N a b c t) (f.gp t) (f.gm t) z

theorem pathLabel_meas {N a b c C : ℝ} (f : PathFamily N a b c C) :
    Measurable (Function.uncurry (pathLabel f)) := by
  have G (p : ℕ) : Measurable (fun v : ℝ × ℝ => traceDensity p (f.gp v.1) (f.gm v.1) v.2) :=
    ((f.gp_meas.pow_const p).add (f.gm_meas.pow_const p)).sub
      (measurable_const.mul (init_measurable.comp measurable_snd))
  let U := fun v : ℝ × ℝ => C*decay b v.1
  let S := fun v : ℝ × ℝ => selfVelocity N a b c v.1
  have mU : Measurable U := by unfold U decay;fun_prop
  have mS : Measurable S := by unfold S selfVelocity decay;fun_prop
  exact (mU.neg.mul (G 1)).add (mS.mul ((G 1).sub (G 2)))

private theorem traces_abs {W : ℝ} {gp gm : ℝ → ℝ} (tube : Tube W gp gm) (z : ℝ) (k : ℕ) :
    |traceDensity k gp gm z|≤2 := by
  have hp := tube.plus_range z
  have hm := tube.minus_range z
  have h₁ := pow_le_one₀ hp.1 hp.2 (n:=k)
  have h₂ := pow_le_one₀ hm.1 hm.2 (n:=k)
  have p₁ := pow_nonneg hp.1 k
  have p₂ := pow_nonneg hm.1 k
  unfold traceDensity initGate
  split <;> apply abs_le.mpr <;> constructor <;> linarith

private theorem outside_flux {W : ℝ} {gp gm : ℝ → ℝ} (tube : Tube W gp gm) {z : ℝ}
    (out : z∉Icc (-W) W) (U s : ℝ) : fluxLabel U s gp gm z=0 := by
  obtain ⟨p,m⟩ := tube.outside z out
  simp only [fluxLabel, traceDensity,p,m,pow_one,initGate]
  split <;> ring

theorem pathLabel_integrable {N a b c C : ℝ} (f : PathFamily N a b c C) (ha : 0<a) (hb : 0<b) :
    Integrable (Function.uncurry (pathLabel f)) ((volume.restrict (Ioi 0)).prod volume) := by
  let U := fun t => C*decay b t
  let S := selfVelocity N a b c
  let V := fun t => |leftV N a b c C t|+|rightV N a b c C t|
  let W := ∫ u in Ioi 0, V u
  let J := Icc (-W) W
  have iu : IntegrableOn U (Ioi 0) := (decay_integrable hb).const_mul C
  have isv : IntegrableOn S (Ioi 0) := ((decay_integrable ha).add ((decay_integrable hb).const_mul c)).div_const _
  have Vint : IntegrableOn V (Ioi 0) := (iu.sub (isv.div_const 2)).abs.add (iu.add (isv.div_const 2)).abs
  have posV (u : ℝ) : 0≤V u := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have width {t : ℝ} (ht : 0≤t) : (∫ u in (0:ℝ)..t,V u) ≤ W := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set Vint (ae_of_all _ posV) (ae_of_all _ fun _ hx => hx.1)
  have spatial : Integrable (J.indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const (s:=J) (μ:=volume) (by simp [J])).integrable_indicator measurableSet_Icc
  have amp := (iu.abs.mul_const 2).add (isv.abs.mul_const 4)
  apply (amp.mul_prod spatial).mono' (pathLabel_meas f).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
    (ae_restrict_mem (μ:=volume) measurableSet_Ioi)] with p ht
  obtain ⟨t,z⟩ := p
  change 0<t at ht
  let w := ∫ u in (0:ℝ)..t,V u
  have tube : Tube w (f.gp t) (f.gm t) := tube_on_finite f ht.le
  have sub : Icc (-w) w ⊆ J := Icc_subset_Icc (neg_le_neg (width ht.le)) (width ht.le)
  change |fluxLabel (U t) (S t) (f.gp t) (f.gm t) z| ≤ (|U t| *2+|S t| *4)*J.indicator (fun _ => (1:ℝ)) z
  by_cases hz : z∈J
  · rw [indicator_of_mem hz,mul_one]
    unfold fluxLabel
    apply (abs_add_le ..).trans
    rw [abs_mul (-(U t)),abs_neg,abs_mul (S t)]
    apply add_le_add (mul_le_mul_of_nonneg_left (traces_abs tube z 1) (abs_nonneg _))
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_sub _ _).trans (by linarith only [traces_abs tube z 1,traces_abs tube z 2])
  · rw [outside_flux tube (fun h => hz (sub h)),indicator_of_notMem hz,mul_zero,abs_zero]

/-- The test of the rescaled empirical strip can be the terminal single-label
flux. Its integral is the integral of the actual projected fractional-gate
moments; integrability on the whole time-label plane is proved above. -/
def terminalLabel {N a b c C : ℝ} (f : PathFamily N a b c C) (z : ℝ) :=
  ∫ t in Ioi 0, pathLabel f t z

theorem terminalLabel_meas {N a b c C : ℝ} (f : PathFamily N a b c C) :
    Measurable (terminalLabel f) := (pathLabel_meas f).stronglyMeasurable.integral_prod_left.measurable

theorem terminalLabel_integrable {N a b c C : ℝ} (f : PathFamily N a b c C) (ha : 0<a) (hb : 0<b) :
    Integrable (terminalLabel f) := (pathLabel_integrable f ha hb).integral_prod_right

theorem terminalLabel_value {N a b c C : ℝ} (f : PathFamily N a b c C) (ha : 0<a) (hb : 0<b) :
    (∫ z, terminalLabel f z)=∫ t in Ioi 0, projected (C*decay b t) (selfVelocity N a b c t) (f.gp t) (f.gm t) := by
  change (∫ z, ∫ t in Ioi 0, pathLabel f t z)=_
  rw [(integral_integral_swap (pathLabel_integrable f ha hb)).symm]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact fluxLabel_integral (tube_on_finite f (le_of_lt ht)) _ _

private theorem timeFlux_int {N a b c C : ℝ} (f : PathFamily N a b c C) (ha : 0<a) (hb : 0<b) :
    IntegrableOn (fun t => projected (C*decay b t) (selfVelocity N a b c t) (f.gp t) (f.gm t)) (Ioi 0) := by
  apply (pathLabel_integrable f ha hb).integral_prod_left.congr
  apply (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ _)
  intro t ht
  exact fluxLabel_integral (tube_on_finite f (le_of_lt ht)) (C*decay b t) (selfVelocity N a b c t)

/-- Released mixed-grid coefficient, now expressed as the sum of independent
physical Gaussian marked terminal tests with no angular prefactor inserted
in these tests. The coefficient convention here is per grid node. -/
theorem mixed_terminal_coefficient {n : ℕ} {τ : ℝ} (ht : 0<τ) (p : MeshPaths n τ)
    (ha : 0<rate0 n τ) (hb : 0<rate1 n τ) :
    ((2+τ)/(π*π*rate0 n τ)) *
      (∑ i, density 0*(∫ m, markFlux τ (fun o => terminalLabel (p i o)) m ∂limitingMarks)) =
      physicalCoefficient p := by
  have e (i : Fin n) := markFlux_integral (F:=fun o => terminalLabel (p i o)) τ ht
    (fun o => terminalLabel_meas _) (fun o => terminalLabel_integrable _ ha hb)
  simp_rw [e,terminalLabel_value _ ha hb]
  unfold physicalCoefficient orientedCoefficient orientationFlux
  have I (d : Bool) (i : Fin n) : IntegrableOn (nodeFlux p i d) (Ioi 0) := timeFlux_int (p i d) ha hb
  dsimp only
  rw [integral_finsetSum Finset.univ (fun i _ => I false i),integral_finsetSum Finset.univ (fun i _ => I true i)]
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  unfold nodeFlux
  ring

/-- The same physical marks compute the unnormalized constant-target
single-rate coefficient, including the leading diagonal sliding moment. -/
theorem constant_terminal_coefficient {n : ℕ} {τ : ℝ} (hn : 0<n) (ht : 0<τ)
    (f : CircleConstKappa.Mesh n τ) (ha : 0<rate0 n τ) (hb : 0<rate1 n τ) :
    (CircleSpectrum.k0 τ/rate0 n τ)*(n:ℝ)*
      (∑ i, density 0*(∫ m, markFlux τ (fun o => terminalLabel (f i o)) m ∂limitingMarks)) =
      CircleConstKappa.single n τ := by
  rw [←CircleConstKappa.physical_eq τ hn ha f]
  have e (i : Fin n) := markFlux_integral (F:=fun o => terminalLabel (f i o)) τ ht
    (fun o => terminalLabel_meas _) (fun o => terminalLabel_integrable _ ha hb)
  simp_rw [e,terminalLabel_value _ ha hb]
  unfold CircleConstKappa.physical
  simp only [Fintype.sum_bool,zero_mul,selfVelocity,add_zero,CircleKink.constantResidual,decay,neg_mul]
  rw [←Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  ring

end CircleFiniteWidth.ReLUGaussianFlux
