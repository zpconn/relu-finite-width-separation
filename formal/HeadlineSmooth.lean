import SmoothPopulationSlope
import SmoothPathsExistence
import SmoothBias
import SmoothBiasTheorem
import SmoothInterpolation
import SmoothCounterexampleLink
import SmoothProblem
import SmoothStaticAtom
import CircleTangentDrift
import Mathlib.Tactic

/-! Physical observables for the mirrored Gaussian smooth and globally frozen-gate
laws. A width `m = 2 L` network has `L` independent Gaussian pair seeds. The grid
mean of the target is one, and the signed two-rate contrast is slow minus fast,
multiplied by `N²`. -/
noncomputable section
open scoped NNReal Topology
open Filter MeasureTheory Real CircleTangentDrift
namespace CircleFiniteWidth.HeadlineSmooth
open SmoothStaticAtom SmoothBias

/-- Physical grid mean of the target before conversion to RMS coordinates. -/
def gridMean {N : ℕ} (y : Fin N → ℝ) : ℝ := (∑ i, y i)/(N:ℝ)

/-- Population comparison slope, independent of the chosen mean-one target. -/
def populationReference (N : ℕ) [NeZero N] (M : Model) (t : Option ℝ) :=
  paired N (fun q => SmoothPopulationSlope.populationSlope N M (rate q) t)

/-- Both training copies and both mirror partners use the same sample. -/
def positive {N L : ℕ} (M : Model) (y : Fin N → ℝ) : Branch L :=
  fun q z => SmoothPathsExistence.positive M (rate q) z y

def negative {N L : ℕ} (M : Model) (y : Fin N → ℝ) : Branch L :=
  fun q z => SmoothPathsExistence.negative M (rate q) z y

theorem physical {N L : ℕ} (M : Model) (y : Fin N → ℝ) :
    Physical M y (positive (L:=L) M y) (negative M y) := by
  exact ⟨fun q z => SmoothPathsExistence.paths M (rate_pos q) z y,
    fun q j t ht => SmoothPathsExistence.positive_measurable M (rate_pos q) y j t ht,
    fun q j t ht => SmoothPathsExistence.negative_measurable M (rate_pos q) y j t ht⟩

/-- Unconditional Gaussian mean of the actual two-rate contrast. -/
def gaussianSlope {N : ℕ} (L : ℕ) (M : Model) (y : Fin N → ℝ) (t : Option ℝ) :=
  slope N M (positive (L:=L) M y) (negative M y) t

/-- Same observable conditional on one common event for both rates. -/
def conditionalSlope {N : ℕ} (L : ℕ) (M : Model) (y : Fin N → ℝ) (t : Option ℝ)
    (G : Set (Sample L)) :=
  (∫ z in G, contrast N M (positive M y) (negative M y) t z ∂SmoothCoercivity.samples SmoothCoercivity.gaussianParam L)/
    (SmoothCoercivity.samples SmoothCoercivity.gaussianParam L).real G

theorem reference_eq {N : ℕ} [NeZero N] {M : Model} {D : ℝ≥0} (growth : M.growth D)
    {lam : ℝ} (hl : 0<lam) (gap : PopulationGap N M lam) (y : Fin N → ℝ)
    (hy : gridMean y=1) (t : Option ℝ) : reference M y t = populationReference N M t := by
  unfold reference populationReference
  congr 1
  funext q
  exact SmoothPopulationSlope.mean_one_slope growth rate y hy (fun d => ⟨lam,hl,gap d⟩) q t

/-- At mean one the signed shortfall used by the estimates is exactly the
population slope minus the Gaussian mean of the physical contrast. -/
theorem shortfall_eq {N : ℕ} [NeZero N] {M : Model} {D : ℝ≥0} (growth : M.growth D)
    {lam : ℝ} (hl : 0<lam) (gap : PopulationGap N M lam) (y : Fin N → ℝ)
    (hy : gridMean y=1) (L : ℕ) (t : Option ℝ) :
    shortfall M y (positive (L:=L) M y) (negative M y) t =
      populationReference N M t - gaussianSlope L M y t := by
  rw [shortfall,reference_eq growth hl gap y hy]
  rfl

theorem conditionalShortfall_eq {N : ℕ} [NeZero N] {M : Model} {D : ℝ≥0} (growth : M.growth D)
    {lam : ℝ} (hl : 0<lam) (gap : PopulationGap N M lam) (y : Fin N → ℝ)
    (hy : gridMean y=1) (L : ℕ) (t : Option ℝ) (G : Set (Sample L)) :
    conditionalShortfall M y (positive (L:=L) M y) (negative M y) t G =
      populationReference N M t - conditionalSlope L M y t G := by
  rw [conditionalShortfall,reference_eq growth hl gap y hy]
  rfl

/-- Strict positive definiteness of the Gaussian Gram on the training grid, at
both physical rates. It supplies one common spectral gap by compactness. -/
def positiveGram (N : ℕ) (M : Model) : Prop :=
  ∀ q (v : Grid N), v ≠ 0 → 0 < inner ℝ v ((populationAtom N M (rate q)).1 v)

theorem gap_of_positiveGram {N : ℕ} [NeZero N] {M : Model} (hp : positiveGram N M) :
    ∃ k > 0, PopulationGap N M k := by
  have perRate (q : Bool) : ∃ k > 0, CircleSmoothStatic.Coercive k (populationAtom N M (rate q)).1 := by
    let A := (populationAtom N M (rate q)).1
    let f := fun v : Grid N => inner ℝ v (A v)
    have cf : Continuous f := continuous_id.inner A.continuous
    obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:Grid N) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) cf.continuousOn
    have hnorm : ‖u‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hu
    have nz : u ≠ 0 := by intro e; simp [e] at hnorm
    refine ⟨f u,hp q u nz,?_⟩
    intro v
    by_cases z : v=0
    · simp [z]
    have hv : ‖v‖⁻¹ • v ∈ Metric.sphere (0:Grid N) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖v‖⁻¹),inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)]
    have h := hm hv
    change f u ≤ inner ℝ (‖v‖⁻¹ • v) (A (‖v‖⁻¹ • v)) at h
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right] at h
    have he := mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)
    convert he using 1
    field_simp [norm_ne_zero_iff.mpr z]
    rfl
  obtain ⟨a,ha,la⟩ := perRate false
  obtain ⟨b,hb,lb⟩ := perRate true
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro q v
  cases q
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (la v)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (lb v)

/-- Bounded first, second and third derivatives, with a single fixed bound
large enough to include the finite intercept at the origin. -/
def boundedDerivatives (σ : ℝ → ℝ) : Prop :=
  ∃ D : ℝ, 1≤D ∧ |σ 0|≤D ∧ (∀ z, |deriv σ z|≤D) ∧
    (∀ z, |deriv (deriv σ) z|≤D) ∧ (∀ z, |deriv (deriv (deriv σ)) z|≤D)

/-- Uniform over the full exponential window. The expectation is taken before
the absolute value. The same constants apply to every positive pair count. -/
def finiteTimeLaw {N : ℕ} [NeZero N] (M : Model) (y : Fin N → ℝ) : Prop :=
  ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ L : ℕ, 0<L → ∀ T : ℝ, 0≤T → T≤exp (c*(2*L)) →
    |populationReference N M (some T) - gaussianSlope L M y (some T)| ≤ C/(2*L)

/-- Each individual parameter has a limit that realizes exact interpolation of
all training labels. The evaluated population readout also converges. -/
def interpolates {N L : ℕ} (M : Model) (y : Fin N → ℝ) (z : Sample L) (d : Bool) : Prop :=
  let P := positive M y d z
  let Q := negative M y d z
  (∃ p q : Fin L → MirrorParity.Param,
    (∀ j, Tendsto (P j) atTop (𝓝 (p j))) ∧ (∀ j, Tendsto (Q j) atTop (𝓝 (q j))) ∧
    MirrorParity.residual (SmoothKernelMotion.kick L) (SmoothGoodDynamics.training M z) y p q = 0) ∧
  Tendsto (fun t : ℝ => observed M (positive M y) (negative M y) z d (some t)) atTop
    (𝓝 (observed M (positive M y) (negative M y) z d none))

/-- Conditional literal infinite-time law on one common measurable event where
both copies converge and interpolate. The exceptional probability decays
exponentially in the total width `2 L`. -/
def conditionalEndpointLaw {N : ℕ} [NeZero N] (M : Model) (y : Fin N → ℝ) : Prop :=
  ∃ b C : ℝ, 0<b ∧ 0≤C ∧ ∀ᶠ L : ℕ in atTop, ∃ G : Set (Sample L),
    MeasurableSet G ∧ (SmoothCoercivity.samples SmoothCoercivity.gaussianParam L).real Gᶜ ≤
      4*(N:ℝ)^2*exp (-b*(2*L)) ∧
    1/2 ≤ (SmoothCoercivity.samples SmoothCoercivity.gaussianParam L).real G ∧
    (∀ z∈G, ∀ d, interpolates M y z d) ∧
    |populationReference N M none - conditionalSlope L M y none G| ≤ C/(2*L)

/-- All-seed endpoint law, with its signed contrast integrated on the whole
Gaussian sample space. -/
def unconditionalEndpointLaw {N : ℕ} [NeZero N] (M : Model) (y : Fin N → ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ L : ℕ, 0<L →
    |populationReference N M none - gaussianSlope L M y none| ≤ C/(2*L)

/-- Shared proof on the actual pair of canonical solutions at the same random seed. -/
private theorem smooth_frozen_bounds {N : ℕ} [NeZero N] {M : Model} (D : ℝ≥0) (hD : 1≤(D:ℝ))
    (growth : M.growth D) (jets : SmoothGoodDynamics.jets M D) {k : ℝ} (hk : 0<k)
    (gap : PopulationGap N M k) (y : Fin N → ℝ) (hy : gridMean y=1) :
    finiteTimeLaw M y ∧ conditionalEndpointLaw M y := by
  have hn := NeZero.pos N
  constructor
  · obtain ⟨c,C,hc,hC,large⟩ := SmoothBiasTheorem.finite_window_all hn D hD jets k hk gap y
    refine ⟨c,C,hc,hC,?_⟩
    intro L hL T hT ht
    rw [←shortfall_eq growth hk gap y hy]
    exact large L hL _ _ (physical M y) T hT ht
  · obtain ⟨b,C,hb,hC,large⟩ := SmoothBiasTheorem.conditional_endpoint hn D hD jets k hk gap y
    refine ⟨b,C,hb,hC,?_⟩
    filter_upwards [large] with L h
    obtain ⟨G,mg,rare,mass,⟨R,trains⟩,obs⟩ := h
    obtain ⟨lim,err⟩ := obs _ _ (physical M y)
    refine ⟨G,mg,?_,mass,?_,?_⟩
    · convert rare using 1
      simp [SmoothCoercivity.Entry,pow_two]; ring
    · intro z hz d
      refine ⟨?_,lim z hz d⟩
      exact (SmoothGoodDynamics.interpolate_on_trainsOn hD jets
        ((physical M y).paths d z) (trains z hz)).2
    · rw [←conditionalShortfall_eq growth hk gap y hy]
      exact err

/-- The smooth Gaussian law on a fixed odd grid, from bounded derivatives
and strict positive definiteness of the true population Gram. -/
theorem smooth_law {N : ℕ} [NeZero N] (_hn : 3≤N) (_hodd : Odd N)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ 3 σ) (derivatives : boundedDerivatives σ)
    (gap : positiveGram N (.smooth σ hσ)) (y : Fin N → ℝ) (hy : gridMean y=1) :
    finiteTimeLaw (.smooth σ hσ) y ∧ conditionalEndpointLaw (.smooth σ hσ) y := by
  obtain ⟨D,hD,h0,h1,h2,h3⟩ := derivatives
  let d : ℝ≥0 := ⟨D,zero_le_one.trans hD⟩
  obtain ⟨k,hk,hg⟩ := gap_of_positiveGram gap
  apply smooth_frozen_bounds d hD (smooth_growth σ hσ d h0 (fun z => h1 z))
    (SmoothGoodDynamics.smooth_jets hσ h0 h1 h2 h3) hk hg y hy

/-- Globally frozen-gate ReLU also admits the unrestricted infinite-time
law. The grid gap at both rates follows from its actual sampled spectrum. -/
theorem frozen_law {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (y : Fin N → ℝ) (hy : gridMean y=1) :
    finiteTimeLaw .frozen y ∧ conditionalEndpointLaw .frozen y ∧ unconditionalEndpointLaw .frozen y := by
  obtain ⟨k,hk,gap⟩ := frozen_population_gap hn ho
  obtain ⟨hf,hc⟩ := smooth_frozen_bounds 1 le_rfl frozen_growth (SmoothGoodDynamics.frozen_jets le_rfl)
    hk gap y hy
  refine ⟨hf,hc,?_⟩
  obtain ⟨C,hC,large⟩ := SmoothBiasTheorem.frozen_endpoint_all hn ho y
  refine ⟨C,hC,?_⟩
  intro L hL
  rw [←shortfall_eq frozen_growth hk gap y hy]
  exact large L hL _ _ (physical .frozen y)

/-- Every single frozen seed, including those outside the coercivity event,
has the literal circle endpoint used in the unconditional law. -/
theorem frozen_every_seed {N L : ℕ} (hN : 0<N) (hL : 0<L) (y : Fin N → ℝ) (q : Bool)
    (z : Sample L) : Tendsto (fun t : ℝ => observed .frozen (positive .frozen y) (negative .frozen y) z q (some t))
      atTop (𝓝 (observed .frozen (positive .frozen y) (negative .frozen y) z q none)) :=
  ((FrozenEndpointMoment.single_endpoint hN y q).choose_spec.2 L hL _ _ (physical .frozen y) z).1

/-- The same bounded smooth activation satisfies the two proved laws, and at all
widths `6b` with `b≥8` the positive part of the actual signed endpoint contrast has
infinite integral already on a measurable set of convergent Gaussian initializations. -/
theorem sharpness :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ActivationBands.sigma ∧ (∀ n : ℕ, ∃ C : ℝ, ∀ x, |iteratedDeriv n ActivationBands.sigma x|≤C) ∧
    gridMean CounterModel.target=1 ∧ positiveGram 3 SmoothCounterexampleLink.model ∧
    finiteTimeLaw SmoothCounterexampleLink.model CounterModel.target ∧
    conditionalEndpointLaw SmoothCounterexampleLink.model CounterModel.target ∧
    ∀ b : ℕ, 8≤b → let M := SmoothCounterexampleLink.model
      let y := CounterModel.target
      let P := positive (L:=3*b) M y
      let Q := negative (L:=3*b) M y
      MeasurableSet (SmoothCounterexampleLink.rare b) ∧
      (∀ z∈SmoothCounterexampleLink.rare b, ∀ d, interpolates M y z d) ∧
      (∫⁻ z in SmoothCounterexampleLink.rare b, ENNReal.ofReal (contrast 3 M P Q none z)
        ∂SmoothCoercivity.samples SmoothCoercivity.gaussianParam (3*b)) = ⊤ ∧
      ¬ Integrable (contrast 3 M P Q none) (SmoothCoercivity.samples SmoothCoercivity.gaussianParam (3*b)) := by
  obtain ⟨cinf,allD,k,hk,gap⟩ := SmoothCounterexampleLink.analytic_hypotheses
  have hp : positiveGram 3 SmoothCounterexampleLink.model := fun q v hv =>
    (mul_pos hk (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (gap q v)
  have hmean : gridMean CounterModel.target=1 := SmoothCounterexampleLink.target_mean
  obtain ⟨f,c⟩ := smooth_law (by decide : 3≤3) (by decide) _ ActivationBands.sigma_smooth
    SmoothCounterexampleLink.derivative_witness hp _ hmean
  refine ⟨cinf,allD,hmean,hp,f,c,?_⟩
  intro b hb
  have h := physical (L:=3*b) SmoothCounterexampleLink.model CounterModel.target
  exact ⟨SmoothCounterexampleLink.measurable_rare b,
    fun _ hz q => ⟨SmoothCounterexampleLink.on_boxes_interpolate hb h hz q,by
      obtain ⟨v,hv⟩ := SmoothCounterexampleLink.on_boxes_converge hb h hz q
      simpa only [observed,hv.limUnder_eq] using hv⟩,
    SmoothCounterexampleLink.restricted_contrast_top hb h,SmoothCounterexampleLink.contrast_not_integrable hb h⟩

end CircleFiniteWidth.HeadlineSmooth
