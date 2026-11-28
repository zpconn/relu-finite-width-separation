module
public import ReLULocalizationEvent
public import ReLUMirroredLocalization
import all CircleInitializationConcentration
import all SmoothStaticAtom
import all SmoothStaticTaylor
import all CircleTangentDrift
import all SmoothCoercivity
import all MirrorParity
import all ReLUExperiment
import Mathlib.Tactic

/-! The initial live ReLU Gram and population row are the same coupled
Gaussian atom as the frozen model at time zero. Their nonlinear resolvent
has signed mean of order 1/m on the localization event. -/
public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Real
open CircleFlowPath CircleEscapeBridge CircleTangentDrift CircleInitializationConcentration
open MirrorParity CircleFiniteWidth.SmoothStaticAtom CircleFiniteWidth.SmoothCoercivity
open CircleFiniteWidth.SmoothReadout CircleFiniteWidth.SmoothEnergy
open CircleFiniteWidth.ReLUExperiment CircleFiniteWidth.ReLUMirroredLocalization
namespace CircleFiniteWidth.ReLUTubeProbability

theorem live_raw (τ : ℝ) (x y : Plane) (p : Atom) :
    raw .frozen τ (FrozenPopulation.split p) x y = weightedAtom τ x y p := by
  let v := fun j : Fin 2 => if j = 0 then x else y
  have h := FrozenPopulation.frozen_atom_identity (fun _ => τ) v false 0 1 p
  have a : v 0 = x := by simp [v]
  have b : v 1 = y := by simp [v]
  rw [a,b] at h
  change raw .frozen τ (FrozenPopulation.split p) x y / (2:ℝ) = weightedAtom τ x y p / 2 at h
  linarith only [h]

/-- The radians Haar integral and the predecessor's unit-turn integral agree for any scalar mark. -/
theorem angle_units (f : Plane → ℝ) :
    (1/(2*π))*(∫ u, f (anglePoint u) ∂angles) = ∫ u, f (phase u) ∂angularLaw := by
  let g := fun u => f (anglePoint u)
  change (1/(2*π))*(∫ u in Icc (0:ℝ) (2*π), g u) = ∫ u in Ioc (0:ℝ) 1, g (2*π*u)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π),
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_mul_left _ (by positivity : 2*π≠0)]
  simp [one_div]

theorem empirical_live_operators {N L : ℕ} (hL : 0<L) (τ : ℝ) (z : Fin L → Param) :
    empiricalAtom N .frozen τ z =
      (ReLULocalization.initialOp τ (initial z),rowOp (populationRow τ (initial z) (startGates (initial z)))) := by
  let ω := (sampleEquiv L).symm z
  have hz (k : Fin L) : FrozenPopulation.split (fun l => ω (k,l)) = z k := by
    change (sampleEquiv L ω) k = z k
    rw [MeasurableEquiv.apply_symm_apply]
  have e (x y : Plane) :
      entry τ (mirror ω) (mirror ω) x y (fun j => actualGate (pre (mirror ω) j x))
        (fun j => actualGate (pre (mirror ω) j y)) =
        (L:ℝ)⁻¹*∑ j, raw .frozen τ (z j) x y := by
    rw [weightedAtom_initial (by omega),mirror_average _ _ (fun p => by simp [reflectAtom,weightedAtom])]
    simp only [sampleAverage,← live_raw, hz]
  rw [empirical_assembly]
  apply Prod.ext
  · apply congrArg gramOp
    funext i j
    simp only [Prod.smul_fst,Pi.smul_apply,smul_eq_mul,Prod.fst_sum,Finset.sum_apply,entries]
    exact (e (circleGrid N i) (circleGrid N j)).symm
  · apply congrArg rowOp
    funext i
    simp only [Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Prod.snd_sum,Finset.sum_apply,entries]
    change _ = ∫ u, entry τ (mirror ω) (mirror ω) (phase u) (circleGrid N i)
      (fun j => actualGate (pre (mirror ω) j (phase u)))
      (fun j => actualGate (pre (mirror ω) j (circleGrid N i))) ∂angularLaw
    simp_rw [e]
    have hterm (j : Fin L) : Integrable (fun u => raw .frozen τ (z j) (anglePoint u) (circleGrid N i)) angles :=
      angular_integrable frozen_growth τ _ _ (grid_unit' N i)
    rw [← angle_units (fun x => (L:ℝ)⁻¹*∑ j, raw .frozen τ (z j) x (circleGrid N i)),
      integral_const_mul,integral_finsetSum _ (fun j _ => hterm j)]
    simp only [←Finset.mul_sum]
    ring

set_option maxHeartbeats 800000 in
/-- The finite and terminal resolvent estimates hold for the true initial
joint Gram/row atom, including their covariance. -/
theorem centered_on_sampleGood {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N)
    {A : ℝ} (hA : 0<A) (q : Bool) (y : Fin N → ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ L : ℕ in atTop, ∀ t : Option ℝ, CircleSmoothStatic.admissible t →
      let G := sampleGood N L (A/rootWidth L) (1/√(rootWidth L))
      |∫ z in G, CircleSmoothStatic.observable (rmsCoordinates y) t
          (ReLULocalization.initialOp (SmoothBias.rate q) (initial z),
           rowOp (populationRow (SmoothBias.rate q) (initial z) (startGates (initial z)))) -
        CircleSmoothStatic.observable (rmsCoordinates y) t (populationAtom N .frozen (SmoothBias.rate q))
          ∂samples gaussianParam L| ≤ C/(L+L:ℝ) := by
  let k := contraction N
  have hk : 0<k := contraction_pos (by omega)
  let τ := SmoothBias.rate q
  let a := atom N .frozen τ
  have gap : CircleSmoothStatic.Coercive (2*k) (populationAtom N .frozen τ).1 := by
    rw [← population_kernel]; exact kernel_coercive hn ho q
  have weak : CircleSmoothStatic.Coercive k (populationAtom N .frozen τ).1 := fun v =>
    (mul_le_mul_of_nonneg_right (by linarith only [hk] : k≤2*k) (sq_nonneg _)).trans (gap v)
  obtain ⟨D,hD,hfail⟩ := good_superpolynomial N hA 1
  obtain ⟨C,hC,h⟩ := CircleSmoothStatic.expected_static_on_good gaussianParam
    (atom_L2 frozen_growth τ (N:=N)) hk weak (rmsCoordinates y) D hD
  refine ⟨2*C,by positivity,?_⟩
  have tw : Tendsto rootWidth atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun L : ℕ => Nat.le_add_right L L) tendsto_id))
  have small : ∀ᶠ L : ℕ in atTop, 2*(1/√(rootWidth L)) ≤ k := by
    have ht : Tendsto (fun L => 2*(1/√(rootWidth L))) atTop (nhds 0) := by
      simpa using (tendsto_sqrt_atTop.comp tw).inv_tendsto_atTop.const_mul (2:ℝ)
    exact ht.eventually_le_const hk
  filter_upwards [hfail,small,eventually_gt_atTop 0] with L fail hs hL
  let G := sampleGood N L (A/rootWidth L) (1/√(rootWidth L))
  have hl : 0<(L:ℝ) := by exact_mod_cast hL
  have hf : (samples gaussianParam L).real Gᶜ ≤ D/L :=
    (by simpa only [pow_one] using fail : _ ≤ D/(L+L:ℝ)) |>.trans
    (div_le_div_of_nonneg_left hD hl (by linarith))
  have core (z : Fin L → Param) (hz : z ∈ G) : CircleSmoothStatic.Coercive k (empiricalAtom N .frozen τ z).1 := by
    have close := (sampleGood_physical hL (one_div_nonneg.mpr (sqrt_nonneg _)) hz).2.2.2 q
    change ‖ReLULocalization.initialOp τ (initial z) - ReLUMirroredLocalization.kernel N q‖ ≤ _ at close
    rw [population_kernel] at close
    change ‖ReLULocalization.initialOp τ (initial z) - (populationAtom N .frozen τ).1‖ ≤ _ at close
    rw [empirical_live_operators hL]
    have est := CircleSmoothStatic.coercive_of_close gap close
    exact fun v => (mul_le_mul_of_nonneg_right (by linarith : k≤2*k-2*(1/√(rootWidth L))) (sq_nonneg _)).trans (est v)
  intro t ht
  have bound := h L hL G (sampleGood_measurable N L hL _ _) hf core t ht
  change |∫ z in G, CircleSmoothStatic.observable (rmsCoordinates y) t (empiricalAtom N .frozen τ z) -
    CircleSmoothStatic.observable (rmsCoordinates y) t (populationAtom N .frozen τ) ∂samples gaussianParam L| ≤ C/L at bound
  simp_rw [empirical_live_operators hL] at bound
  exact bound.trans_eq (by field_simp; ring)

end CircleFiniteWidth.ReLUTubeProbability
