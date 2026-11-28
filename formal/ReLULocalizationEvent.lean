module
public import ReLUTubeProbability
public import SmoothBias
import all SmoothEnergy
import all CircleUniformMargins
import all CircleInitializationConcentration
import all CircleTangentDrift
import Mathlib.Tactic

/-! A simultaneous initialization event on the independent half of the mirrored network. -/
public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set CircleFlowPath CircleEscapeBridge
open CircleTangentDrift CircleInitializationConcentration CircleGridSpectrum
open CircleFiniteWidth.SmoothEnergy
namespace CircleFiniteWidth.ReLUTubeProbability

@[expose] def reflectAtom (z : Atom) : Atom := fun k => if k=0 then -z k else z k

/-- Even one-neuron marks average to exactly the independent half's average. -/
theorem mirror_average {L : ℕ} (ω : Seed L) (f : Atom → ℝ) (hf : ∀ a, f (reflectAtom a)=f a) :
    sampleAverage f (mirror ω) = sampleAverage f ω := by
  simp only [sampleAverage,Fin.sum_univ_add,mirror,Fin.addCases_left,Fin.addCases_right]
  change _ * (_ + ∑ i : Fin L, f (reflectAtom (fun k => ω (i,k)))) = _
  simp_rw [hf]
  push_cast
  by_cases h : (L:ℝ)=0
  · simp [h]
  · field_simp

private theorem mirror_energy {L : ℕ} (ω : Seed L) : meanEnergy (mirror ω)=meanEnergy ω := by
  have eq {m : ℕ} (z : Seed m) : meanEnergy z = sampleAverage atomEnergy z := by
    rw [meanEnergy,sampleAverage,← div_eq_inv_mul]; simp_rw [length_sq]; rfl
  rw [eq,eq,mirror_average _ _ (fun z => by simp [reflectAtom,atomEnergy])]

theorem mirror_margin {L : ℕ} (ω : Seed L) (ρ : ℝ) (x : ℝ × ℝ) :
    marginMass (mirror ω) ρ x = marginMass ω ρ x := by
  rw [margin_initial,margin_initial]
  apply mirror_average
  intro z
  unfold marginAtom
  rw [show atomEnergy (reflectAtom z)=atomEnergy z by simp [atomEnergy,reflectAtom]]
  rfl

theorem mirror_gram {N L : ℕ} (hL : 0<L) (τ : ℝ) (ω : Seed L) :
    gridGram (N:=N) τ (mirror ω) (startGates (mirror ω)) = gridGram τ ω (startGates ω) := by
  ext i j
  unfold gridGram startGates
  rw [weightedAtom_initial (by omega),weightedAtom_initial hL]
  apply mirror_average
  intro z
  simp [reflectAtom,weightedAtom]

/-- All bounds use total size L+L for dynamics and L independent Gaussian triples for concentration. -/
def good (N L : ℕ) [NeZero N] (ρ u : ℝ) : Set (Seed L) :=
  {ω | (∀ d : Bool, GoodInit (SmoothBias.rate d) ρ u (sampledMatrix (SmoothBias.rate d))
     (fun _ : Fin N => CircleSpectrum.k0 (SmoothBias.rate d)) ω) ∧
    (∀ i : Fin N, marginMass ω ρ (circleInput N i) < 16*ρ) ∧
    ∀ j : Fin L, ω (j,0) ≠ 0}

theorem good_measurable (N L : ℕ) [NeZero N] (hL : 0<L) (ρ u : ℝ) : MeasurableSet (good N L ρ u) := by
  apply MeasurableSet.inter (measurable_forall_finite (fun d => measurable_goodInit hL _ _ _ _ _))
  apply MeasurableSet.inter
  · apply measurable_forall_finite
    intro i
    simp_rw [margin_initial]
    exact measurableSet_lt (sampleAverage_meas (margin_meas _ measurable_const measurable_id)) measurable_const
  · apply measurable_forall_finite
    intro j
    exact (measurableSet_singleton 0).preimage (measurable_pi_apply (j,0)) |>.compl

private theorem positive_length {m : ℕ} (z : State m) (j : Fin m) (h : z (j,0) ≠ 0) :
    0 < length z j := by
  apply sqrt_pos.mpr
  rw [Fin.sum_univ_three]
  nlinarith [sq_pos_of_ne_zero h,sq_nonneg (z (j,1)),sq_nonneg (z (j,2))]

/-- Deterministic interface to all-time bootstrap in physical coordinates. -/
theorem good_physical {N L : ℕ} [NeZero N] (hL : 0<L) {ρ u : ℝ} (hu : 0≤u)
    {ω : Seed L} (hg : ω ∈ good N L ρ u) :
    meanEnergy (mirror ω) ≤ 4 ∧ (∀ i : Fin N, marginMass (mirror ω) ρ (circleInput N i) ≤ 16*ρ) ∧
    (∀ j, 0 < length (mirror ω) j) ∧ ∀ d : Bool,
    ‖gramOp (gridGram (SmoothBias.rate d) (mirror ω) (startGates (mirror ω))) -
      gramOp (sampledMatrix (N:=N) (SmoothBias.rate d))‖ ≤ 2*u := by
  refine ⟨(mirror_energy ω).trans_le (hg.1 false).energy,
    fun i => (mirror_margin ω ρ _).trans_le (hg.2.1 i).le,?_,?_⟩
  · intro j
    apply positive_length
    refine Fin.addCases ?_ ?_ j
    · intro k; simpa [mirror] using hg.2.2 k
    · intro k
      change Fin.addCases _ _ (Fin.natAdd L k) ≠ (0:ℝ)
      rw [Fin.addCases_right]
      simpa using hg.2.2 k
  · intro d
    rw [mirror_gram hL,← gramOp_sub]
    exact gramOp_norm (NeZero.pos N) (by positivity) (hg.1 d).gram

/-- Probability of the simultaneous event before simplifying the width scales. -/
theorem good_failure {N L : ℕ} [NeZero N] (hL : 0<L) {ρ u : ℝ} (hρ : 0≤ρ) (hρ' : ρ≤1)
    (hu : 0≤u) (hu' : u≤1) : (seedLaw L).real (good N L ρ u)ᶜ ≤
      2*((N+1:ℝ)^2+1)*(2*exp (-(L:ℝ)*u^2/36864)) + N*exp (-(L:ℝ)*ρ) := by
  let A (d : Bool) : Set (Seed L) := {ω | ¬ GoodInit (SmoothBias.rate d) ρ u
    (sampledMatrix (SmoothBias.rate d)) (fun _ : Fin N => CircleSpectrum.k0 (SmoothBias.rate d)) ω}
  let B (i : Fin N) : Set (Seed L) := {ω | 16*ρ ≤ marginMass ω ρ (circleInput N i)}
  let Z (j : Fin L) : Set (Seed L) := {ω | ω (j,0) = 0}
  have ba (d : Bool) := CircleGaussianBernstein.goodInit_exponential (N:=N) hL
    (τ:=SmoothBias.rate d) (by cases d <;> norm_num [SmoothBias.rate]) hρ hρ' hu hu'
  have bb (i : Fin N) : (seedLaw L).real (B i) ≤ exp (-(L:ℝ)*ρ) := by
    unfold B
    simp_rw [margin_initial]
    exact CircleUniformMargins.fixed_radius hL (some i) ρ hρ hρ'
  have bz (j : Fin L) : (seedLaw L).real (Z j) = 0 := by
    have := nullSingletonClass_gaussianReal (μ:=0) (by norm_num : (1:NNReal)≠0)
    have h := (measurePreserving_eval (fun _ : Fin L × Fin 3 => gaussianReal 0 1) (j,0)).measureReal_preimage
      (measurableSet_singleton (0:ℝ)).nullMeasurableSet
    change (seedLaw L).real (Function.eval (j,0) ⁻¹' {0})=0
    exact h.trans (by simp [Measure.real])
  have inc : (good N L ρ u)ᶜ ⊆ (⋃ d, A d) ∪ (⋃ i, B i) ∪ (⋃ j, Z j) := by
    intro ω h
    by_contra! H
    simp only [mem_union,mem_iUnion,not_or,not_exists,A,B,Z,mem_ofPred_eq,not_not,not_le] at H
    exact h ⟨H.1.1,H.1.2,H.2⟩
  have uu := (measureReal_mono (μ:=seedLaw L) inc).trans (measureReal_union_le _ _)
  have ab := measureReal_union_le (μ:=seedLaw L) (⋃ d,A d) (⋃ i,B i)
  have aa := (measureReal_iUnion_fintype_le (μ:=seedLaw L) A).trans (Finset.sum_le_sum (fun d _ => ba d))
  have ab' := (measureReal_iUnion_fintype_le (μ:=seedLaw L) B).trans (Finset.sum_le_sum (fun i _ => bb i))
  have az := measureReal_iUnion_fintype_le (μ:=seedLaw L) Z
  simp only [bz,Finset.sum_const_zero] at az
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at aa ab'
  linarith

open CircleFiniteWidth.SmoothReadout CircleFiniteWidth.SmoothCoercivity MirrorParity

/-- The same event in the physical product of independent Gaussian triples. -/
def sampleGood (N L : ℕ) [NeZero N] (ρ u : ℝ) : Set (Fin L → Param) :=
  (sampleEquiv L).symm ⁻¹' good N L ρ u

theorem sampleGood_measurable (N L : ℕ) [NeZero N] (hL : 0<L) (ρ u : ℝ) :
    MeasurableSet (sampleGood N L ρ u) :=
  (good_measurable N L hL ρ u).preimage (sampleEquiv L).symm.measurable

theorem sampleGood_failure {N L : ℕ} [NeZero N] (hL : 0<L) {ρ u : ℝ}
    (hρ : 0≤ρ) (hρ' : ρ≤1) (hu : 0≤u) (hu' : u≤1) :
    (samples gaussianParam L).real (sampleGood N L ρ u)ᶜ ≤
      2*((N+1:ℝ)^2+1)*(2*exp (-(L:ℝ)*u^2/36864)) + N*exp (-(L:ℝ)*ρ) := by
  rw [show (sampleGood N L ρ u)ᶜ = (sampleEquiv L).symm ⁻¹' (good N L ρ u)ᶜ from rfl,
    (sampleEquiv_law L).symm.measureReal_preimage (good_measurable N L hL ρ u).compl.nullMeasurableSet]
  exact good_failure hL hρ hρ' hu hu'

theorem sampleGood_physical {N L : ℕ} [NeZero N] (hL : 0<L) {ρ u : ℝ} (hu : 0≤u)
    {z : Fin L → Param} (hg : z ∈ sampleGood N L ρ u) :
    let ω := (sampleEquiv L).symm z
    meanEnergy (mirror ω) ≤ 4 ∧ (∀ i : Fin N, marginMass (mirror ω) ρ (circleInput N i) ≤ 16*ρ) ∧
    (∀ j, 0 < length (mirror ω) j) ∧ ∀ d : Bool,
    ‖gramOp (gridGram (SmoothBias.rate d) (mirror ω) (startGates (mirror ω))) -
      gramOp (sampledMatrix (N:=N) (SmoothBias.rate d))‖ ≤ 2*u :=
  good_physical hL hu hg

/-- Writing b = √m, the three initial scales are ρ=A/b, u=1/√b and failure exp(−c b). -/
@[expose] def rootWidth (L : ℕ) := sqrt (L+L : ℕ)

theorem good_failure_width {N L : ℕ} [NeZero N] (hL : 0<L) {A : ℝ} (hA : 0<A)
    (hw : A ≤ rootWidth L) :
    (samples gaussianParam L).real (sampleGood N L (A/rootWidth L) (1/√(rootWidth L)))ᶜ ≤
      4*((N+1:ℝ)^2+1)*exp (-(1/73728:ℝ)*rootWidth L) +
        N*exp (-(A/2)*rootWidth L) := by
  let b := rootWidth L
  have lb : 1 ≤ b := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤L+L by omega))
  have hb : 0 < b := zero_lt_one.trans_le lb
  have hs : 0 < √b := sqrt_pos.mpr hb
  have e : b^2=(L:ℝ)+L := by dsimp [b,rootWidth]; rw [sq_sqrt (by positivity)]; push_cast; rfl
  have P := sampleGood_failure (N:=N) hL (div_nonneg hA.le hb.le) ((div_le_one hb).mpr hw)
    (one_div_nonneg.mpr hs.le) ((div_le_one hs).mpr (Real.one_le_sqrt.mpr lb))
  have id1 : -(L:ℝ)*(1/√b)^2/36864= -(1/73728:ℝ)*b := by
    rw [div_pow,sq_sqrt hb.le]; field_simp; nlinarith only [e]
  have id2 : -(L:ℝ)*(A/b) = -(A/2)*b := by
    field_simp; linarith only [e]
  change _ ≤ 4*((N+1:ℝ)^2+1)*exp (-(1/73728:ℝ)*b) + N*exp (-(A/2)*b)
  change _ ≤ 2*((N+1:ℝ)^2+1)*(2*exp (-(L:ℝ)*(1/√b)^2/36864)) + N*exp (-(L:ℝ)*(A/b)) at P
  rw [id1,id2] at P
  linarith only [P]

private theorem exp_root_polynomial (D : ℕ) {b a : ℝ} (hb : 0<b) (ha : 0<a) :
    exp (-a*b) ≤ ((2*D).factorial:ℝ) / a^(2*D) / (b^2)^D := by
  have hp := Real.pow_div_factorial_le_exp (a*b) (mul_pos ha hb).le (2*D)
  have fac : 0<((2*D).factorial:ℝ) := by positivity
  rw [neg_mul,exp_neg,inv_eq_one_div]
  rw [div_div,le_div_iff₀ (mul_pos (pow_pos ha _) (pow_pos (sq_pos_of_pos hb) _)),
    div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]
  rw [div_le_iff₀ fac,mul_pow,pow_mul b] at hp
  linarith only [hp]

/-- A single event, independent of D, has arbitrarily small polynomial exceptional probability. -/
theorem good_superpolynomial (N : ℕ) [NeZero N] {A : ℝ} (hA : 0<A) (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℕ in atTop,
      (samples gaussianParam L).real (sampleGood N L (A/rootWidth L) (1/√(rootWidth L)))ᶜ ≤
        C/(L+L:ℝ)^D := by
  let c := (1/73728:ℝ)
  let F := ((2*D).factorial:ℝ)
  refine ⟨4*((N+1:ℝ)^2+1)*(F/c^(2*D))+N*(F/(A/2)^(2*D)),by dsimp [c,F]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 ⌈A^2⌉₊)] with L h
  have hL : 0<L := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans h)
  have ha : A^2≤(L:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans h)
  have bpos : 0<rootWidth L := by unfold rootWidth; positivity
  have hw : A ≤ rootWidth L := Real.le_sqrt_of_sq_le (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) L])
  have b2 : (rootWidth L)^2=(L:ℝ)+L := by unfold rootWidth; rw [sq_sqrt (by positivity),Nat.cast_add]
  apply (good_failure_width hL hA hw).trans
  have h1 := exp_root_polynomial D bpos (show 0<c by norm_num [c])
  have h2 := exp_root_polynomial D bpos (half_pos hA)
  rw [b2] at h1 h2
  dsimp [F,c] at *
  have hsum := add_le_add (mul_le_mul_of_nonneg_left h1 (show 0≤4*((N+1:ℝ)^2+1) by positivity))
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) N))
  exact hsum.trans_eq (by ring)

end CircleFiniteWidth.ReLUTubeProbability
