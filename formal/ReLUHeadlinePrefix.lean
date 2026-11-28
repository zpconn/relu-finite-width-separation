module
public import ReLUTargetModes
public import ReLUMixedCanonical
public import ReLUMeshMark
import all ReLUMeshMark
import all ReLUMixedCanonical
import all KappaConstLimit
import all KappaPositive
import all KappaLargeGrid
import all MeshPhysical
import all NGridIdentification
import all CircleSpectrum
import Mathlib.Tactic

/-! Truncation in physical time of the deterministic marked-face coefficient.
The factors N, τ² and the population zero-mode projection are explicit. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleFiniteMesh CircleKappaLargeGrid CircleKappaGate CircleKappa
open scoped Topology
namespace CircleFiniteWidth.ReLUHeadlinePrefix
open ReLUTargetModes

def amplitude (mixed : Bool) : ℝ := if mixed then 1 else 0
def labels (N : ℕ) (mixed : Bool) := target N (amplitude mixed)
def scale (N : ℕ) (τ : ℝ) := (N:ℝ)*((2+τ)/(π*π*rate0 N τ))*τ^2/(2*π)
def mask (mixed : Bool) (u : ℝ) := if mixed then u else 0
abbrev Mesh (N : ℕ) (mixed : Bool) (τ : ℝ) := (i : Fin N) → (d : Bool) →
  PathFamily N (rate0 N τ) (rate1 N τ) (mask mixed (cos (angle N i))) (mask mixed (speed N i d))

def flux {N : ℕ} {mixed : Bool} {τ : ℝ} (f : Mesh N mixed τ) (i : Fin N) (d : Bool) (t : ℝ) :=
  projected (mask mixed (speed N i d)*decay (rate1 N τ) t)
    (selfVelocity N (rate0 N τ) (rate1 N τ) (mask mixed (cos (angle N i))) t) ((f i d).gp t) ((f i d).gm t)

def singlePrefix {N : ℕ} {mixed : Bool} {τ : ℝ} (f : Mesh N mixed τ) (T : ℝ) :=
  scale N τ * ∑ i, ∑ d, ∫ t in (0:ℝ)..T, flux f i d t

def singleEndpoint {N : ℕ} {mixed : Bool} {τ : ℝ} (f : Mesh N mixed τ) :=
  scale N τ * ∑ i, ∑ d, ∫ t in Ioi (0:ℝ), flux f i d t

/-- The canonical path has Borel positions and gates. The Borel condition on positions
allows evaluation of the finite-time path primitive before taking a Gaussian expectation. -/
def mesh {N : ℕ} (hn : 3≤N) (ho : Odd N) (mixed : Bool) {τ : ℝ} (rt : τ=1/2 ∨ τ=2) : Mesh N mixed τ :=
  match mixed with
  | true => ReLUMixedCanonical.canonical hn ho rt
  | false => fun _ _ => (ReLUFaceExistence.exists_family
        (by exact_mod_cast (show 0<N by omega)) (ReLUMixedCanonical.rates_pos hn ho rt).1.le
        (ReLUMixedCanonical.rates_pos hn ho rt).2.le 0 0).choose

theorem mesh_borel {N : ℕ} (hn : 3≤N) (ho : Odd N) (mixed : Bool) {τ : ℝ} (rt : τ=1/2 ∨ τ=2) (i : Fin N) (d : Bool) :
    Measurable ((mesh hn ho mixed rt) i d).xp.uncurry ∧ Measurable ((mesh hn ho mixed rt) i d).xm.uncurry := by
  cases mixed with
  | true => exact (ReLUMixedCanonical.exists_selected hn ho rt).choose_spec.2 i d
  | false => exact (ReLUFaceExistence.exists_family
        (by exact_mod_cast (show 0<N by omega)) (ReLUMixedCanonical.rates_pos hn ho rt).1.le
        (ReLUMixedCanonical.rates_pos hn ho rt).2.le 0 0).choose_spec

theorem single_tendsto {N : ℕ} {mixed : Bool} {τ : ℝ} (ha : 0<rate0 N τ) (hb : 0<rate1 N τ) (f : Mesh N mixed τ) :
    Tendsto (singlePrefix f) atTop (𝓝 (singleEndpoint f)) := by
  apply Tendsto.const_mul
  apply tendsto_finsetSum;intro i _
  apply tendsto_finsetSum;intro d _
  exact intervalIntegral_tendsto_integral_Ioi (0:ℝ) (ReLUGaussianFlux.timeFlux_int (f i d) ha hb) tendsto_id

theorem constant_eq {N : ℕ} {τ : ℝ} (f : Mesh N false τ) :
    singleEndpoint f=CircleConstKappa.physical τ f := by
  have eq (i : Fin N) (d : Bool) (t : ℝ) : flux f i d t =
      projected 0 (CircleKink.constantResidual N (rate0 N τ) t) ((f i d).gp t) ((f i d).gm t) := by
    simp only [flux,mask,Bool.false_eq_true,ite_false,zero_mul,selfVelocity,add_zero,
      CircleKink.constantResidual,decay,neg_mul]
  simp only [singleEndpoint,CircleConstKappa.physical,eq,scale,CircleSpectrum.k0,pow_two]
  ring

theorem mixed_eq {N : ℕ} {τ : ℝ} (ha : 0<rate0 N τ) (hb : 0<rate1 N τ) (f : Mesh N true τ) :
    singleEndpoint f=N*physicalCoefficient f := by
  have I (d : Bool) (i : Fin N) : IntegrableOn (nodeFlux f i d) (Ioi 0) :=
    ReLUGaussianFlux.timeFlux_int (f i d) ha hb
  change scale N τ*(∑ i,∑ d,∫ t in Ioi 0,nodeFlux f i d t)=_
  unfold physicalCoefficient orientedCoefficient orientationFlux scale
  dsimp only
  rw [integral_finsetSum Finset.univ (fun i _ => I false i),integral_finsetSum Finset.univ (fun i _ => I true i)]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  ring

def coefficient (N : ℕ) (mixed : Bool) := if mixed then ReLUMixedCanonical.kappaMixed N else CircleConstKappa.paired N

def pairedPrefix {N : ℕ} (hn : 3≤N) (ho : Odd N) (mixed : Bool) (T : ℝ) :=
  singlePrefix (mesh hn ho mixed (.inr (rfl : (2:ℝ)=2))) T -
  singlePrefix (mesh hn ho mixed (.inl (rfl : (1/2:ℝ)=1/2))) T

/-- The signed paired prefix converges to the corresponding full coefficient. -/
theorem prefix_tendsto {N : ℕ} (hn : 3≤N) (ho : Odd N) (mixed : Bool) :
    Tendsto (pairedPrefix hn ho mixed) atTop (𝓝 (coefficient N mixed)) := by
  let f := mesh hn ho mixed (.inr (rfl : (2:ℝ)=2))
  let s := mesh hn ho mixed (.inl (rfl : (1/2:ℝ)=1/2))
  obtain ⟨af,bf⟩ := ReLUMixedCanonical.rates_pos hn ho (.inr (rfl : (2:ℝ)=2))
  obtain ⟨as',bs⟩ := ReLUMixedCanonical.rates_pos hn ho (.inl (rfl : (1/2:ℝ)=1/2))
  have lim := (single_tendsto af bf f).sub (single_tendsto as' bs s)
  change Tendsto (fun T => singlePrefix f T-singlePrefix s T) atTop _
  convert lim using 2
  cases mixed with
  | false =>
    exact ((constant_eq f).symm ▸ (constant_eq s).symm ▸ (CircleConstKappa.physical_paired hn ho f s).1).symm
  | true =>
    rw [mixed_eq af bf f,mixed_eq as' bs s,←mul_sub]
    exact ReLUMixedCanonical.realizes hn ho f s (ReLUMixedCanonical.canonical_selected hn ho (.inr rfl)) (ReLUMixedCanonical.canonical_selected hn ho (.inl rfl))

end CircleFiniteWidth.ReLUHeadlinePrefix
