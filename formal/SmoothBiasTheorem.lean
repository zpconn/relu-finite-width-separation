module
public import SmoothGoodMean
public import SmoothBiasRms
public import FrozenEndpointMoment
import all SmoothGoodDynamics
import all SmoothProblem
import all SmoothBias
import all SmoothCoercivity
import all SmoothStaticTaylor
import all SmoothExceptional
import Mathlib.Tactic

/-! Uniform finite-width signed bias estimates in the true nonlinear mirrored
flow. Width is twice the number of independent Gaussian neuron pairs. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set Real CircleSmoothStatic
open CircleFiniteWidth.SmoothGoodDynamics CircleFiniteWidth.SmoothBias CircleFiniteWidth.SmoothCoercivity
open CircleFiniteWidth.SmoothStaticAtom
open scoped NNReal Topology
namespace CircleFiniteWidth.SmoothBiasTheorem

private def error {L N : ℕ} (M : Model) (y : Fin N → ℝ) (P Q : Branch L) (t : Option ℝ) (z : Sample L) :=
  contrast N M P Q t z-reference M y t

private lemma shortfall_abs {L N : ℕ} {M : Model} {y : Fin N → ℝ} {P Q : Branch L}
    {t : Option ℝ} (hD : MemLp (error M y P Q t) 2 (samples gaussianParam L)) :
    |shortfall M y P Q t| = |∫ z, error M y P Q t z ∂samples gaussianParam L| := by
  have h := hD.integrable (by norm_num)
  have c : Integrable (contrast N M P Q t) (samples gaussianParam L) := by
    simpa only [Pi.add_def,error,sub_add_cancel] using h.add (integrable_const (μ:=samples gaussianParam L) (reference M y t))
  unfold shortfall SmoothBias.slope error
  rw [integral_sub c (integrable_const _)]
  simp [abs_sub_comm]

/-- All deterministic horizons through an exponential in total width share a
single error constant. The absolute value is taken after the signed expectation. -/
theorem finite_window {N : ℕ} {M : Model} (hN : 0<N) (D : ℝ≥0) (hD : 1≤(D:ℝ))
    (hj : jets M D) (lam : ℝ) (hl : 0<lam) (gap : PopulationGap N M lam) (y : Fin N → ℝ) :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ᶠ L : ℕ in atTop, ∀ P Q : Branch L, Physical M y P Q →
      ∀ T : ℝ, 0≤T → T≤exp (c*(2*L)) → |shortfall M y P Q (some T)|≤C/(2*L) := by
  obtain ⟨b,H,hb,hH,good⟩ := SmoothGoodMean.good_mean hN D hD hj lam hl gap y
  obtain ⟨K,hK,rms⟩ := SmoothBiasRms.finite_rms hl gap (growth_of_jets hj) y
  let A := 2*(Fintype.card (Entry N):ℝ)
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨b/8,H+8*K*sqrt A/(b/2),by positivity,by positivity,?_⟩
  filter_upwards [good,eventually_gt_atTop (0:ℕ)] with L gs hL
  obtain ⟨R,G,mg,rare,_,_,ctrl⟩ := gs
  intro P Q h T ht time
  obtain ⟨intg,er⟩ := rms L hL P Q h T ht
  rw [shortfall_abs intg]
  apply CircleSmoothExceptional.unconditional_window (D:=error M y P Q (some T)) (G:=G) intg mg
    (by positivity : 0<2*(L:ℝ)) (by positivity : 0<b/2) hA hK (ctrl P Q h (some T) ht).2 _ er _
  · rw [show b/2*(2*(L:ℝ))=b*L by ring]
    simpa only [neg_mul] using rare
  · rwa [show b/2*(2*(L:ℝ))/4=b/8*(2*L) by ring]

/-- The same event works for both rates and all physical solutions. At infinity
the circle predictions have actual limits there, and its conditional signed
shortfall is first order in inverse total width. -/
theorem conditional_endpoint {N : ℕ} {M : Model} (hN : 0<N) (D : ℝ≥0) (hD : 1≤(D:ℝ))
    (hj : jets M D) (lam : ℝ) (hl : 0<lam) (gap : PopulationGap N M lam) (y : Fin N → ℝ) :
    ∃ b C : ℝ, 0<b ∧ 0≤C ∧ ∀ᶠ L : ℕ in atTop, ∃ G : Set (Sample L), MeasurableSet G ∧
      (samples gaussianParam L).real Gᶜ≤2*(Fintype.card (Entry N):ℝ)*exp (-b*(2*L)) ∧
      1/2≤(samples gaussianParam L).real G ∧
      (∃ R : ℕ, ∀ z∈G, SmoothBootstrap.TrainsOn R rate (training M z) y lam z) ∧
      ∀ P Q : Branch L, Physical M y P Q →
      (∀ z∈G, ∀ q, Tendsto (fun t : ℝ => observed M P Q z q (some t)) atTop (𝓝 (observed M P Q z q none))) ∧
      |conditionalShortfall M y P Q none G|≤C/(2*L) := by
  obtain ⟨b,H,hb,hH,good⟩ := SmoothGoodMean.good_mean hN D hD hj lam hl gap y
  have conv (q : Bool) := (comparison_on_trainsOn (M:=M) hN rate q D hD hj y lam hl).choose_spec.2
  refine ⟨b/2,2*H,by positivity,by positivity,?_⟩
  filter_upwards [good,Filter.eventually_all.mpr conv] with L gs limits
  obtain ⟨R,G,mg,rare,prob,trains,ctrl⟩ := gs
  refine ⟨G,mg,?_,prob,⟨R,trains⟩,?_⟩
  · rw [show -(b/2)*(2*(L:ℝ))= -(b*(L:ℝ)) by ring]
    simpa only [neg_mul] using rare
  intro P Q h
  constructor
  · intro z hz q
    have r := (limits q R (h.paths q z) (trains z hz)).1
    change Tendsto _ atTop (𝓝 (limUnder atTop _))
    rwa [r.limUnder_eq]
  · have s := ctrl P Q h none trivial
    rw [conditionalShortfall,abs_sub_comm]
    exact CircleSmoothExceptional.conditional_bias s.1 prob s.2

/-- Unconditional frozen-gate endpoint bias, including every
exceptional seed in the mean. The all-seed polynomial endpoint moment controls
their mass. -/
theorem frozen_endpoint {N : ℕ} (hn : 3≤N) (hodd : Odd N) (y : Fin N → ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ L : ℕ in atTop, ∀ P Q : Branch L, Physical .frozen y P Q →
      |shortfall .frozen y P Q none|≤C/(2*L) := by
  have hN : 0<N := by omega
  obtain ⟨lam,hl,gap⟩ := frozen_population_gap hn hodd
  obtain ⟨b,H,hb,hH,good⟩ := SmoothGoodMean.good_mean hN 1 (by norm_num) (frozen_jets (by norm_num)) lam hl gap y
  obtain ⟨K,hK,rms⟩ := FrozenEndpointMoment.endpoint_contrast_rms hN y
  let A := 2*(Fintype.card (Entry N):ℝ)
  let J := K*sqrt A*((Nat.factorial 39):ℝ)/(b/2)^39
  have hA : 0≤A := by dsimp [A]; positivity
  have hJ : 0≤J := by dsimp [J]; positivity
  refine ⟨H+2*J,by positivity,?_⟩
  filter_upwards [good,eventually_gt_atTop (0:ℕ)] with L gs hL
  obtain ⟨R,G,mg,rare,_,_,ctrl⟩ := gs
  intro P Q h
  obtain ⟨intg,er⟩ := rms L hL P Q h
  have small := CircleSmoothExceptional.polynomial_endpoint (D:=error .frozen y P Q none) (A:=Gᶜ)
    intg 38 (by exact_mod_cast hL : 0<(L:ℝ)) hb hA hK (by simpa only [neg_mul] using rare) er
  have large := (ctrl P Q h none trivial).2
  have ie : Integrable (error .frozen y P Q none) (samples gaussianParam L) := intg.integrable (by norm_num)
  rw [shortfall_abs intg,←integral_add_compl mg ie]
  apply (abs_add_le ..).trans
  exact (add_le_add large small).trans_eq (by dsimp [J]; ring)

/-- An eventual uniform bound and a separate bound at each of the finitely many
smaller widths give one width-independent constant for all positive widths. -/
private lemma fill_widths {P : ℕ → ℝ → Prop} {C : ℝ} (large : ∀ᶠ L : ℕ in atTop, P L C)
    (small : ∀ L : ℕ, ∃ B : ℝ, 0<L → P L B)
    (mono : ∀ L : ℕ, 0<L → ∀ {a b : ℝ}, a≤b → P L a → P L b) :
    ∃ B : ℝ, 0≤B ∧ ∀ L : ℕ, 0<L → P L B := by
  classical
  obtain ⟨k,hk⟩ := eventually_atTop.mp large
  choose B hb using small
  let b := |C|+∑ i ∈ Finset.range k, |B i|
  have ns : 0≤∑ i ∈ Finset.range k, |B i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨b,add_nonneg (abs_nonneg _) ns,?_⟩
  intro L hL
  by_cases h : k≤L
  · exact mono L hL ((le_abs_self C).trans (le_add_of_nonneg_right ns)) (hk L h)
  · have e := Finset.single_le_sum (f:=fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge h))
    exact mono L hL ((le_abs_self _).trans (e.trans (le_add_of_nonneg_left (abs_nonneg _)))) (hb L hL)

private theorem abs_mean_le_rms {L N : ℕ} {M : Model} {y : Fin N → ℝ} {P Q : Branch L}
    {t : Option ℝ} (h : MemLp (error M y P Q t) 2 (samples gaussianParam L)) :
    |shortfall M y P Q t| ≤ sqrt (∫ z, (error M y P Q t z)^2 ∂samples gaussianParam L) := by
  rw [shortfall_abs h]
  simpa using CircleSmoothExceptional.abs_restricted_mean h univ

/-- The unconditional time window also holds at every smaller positive width,
by the all-seed finite-time energy moment at those finitely many widths. -/
theorem finite_window_all {N : ℕ} {M : Model} (hN : 0<N) (D : ℝ≥0) (hD : 1≤(D:ℝ))
    (hj : jets M D) (lam : ℝ) (hl : 0<lam) (gap : PopulationGap N M lam) (y : Fin N → ℝ) :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ L : ℕ, 0<L → ∀ P Q : Branch L, Physical M y P Q →
      ∀ T : ℝ, 0≤T → T≤exp (c*(2*L)) → |shortfall M y P Q (some T)|≤C/(2*L) := by
  obtain ⟨c,K,hc,_,large⟩ := finite_window hN D hD hj lam hl gap y
  obtain ⟨R,hR,rms⟩ := SmoothBiasRms.finite_rms hl gap (growth_of_jets hj) y
  let PropAt (L : ℕ) (B : ℝ) := ∀ P Q : Branch L, Physical M y P Q →
    ∀ T : ℝ, 0≤T → T≤exp (c*(2*L)) → |shortfall M y P Q (some T)|≤B/(2*L)
  have weak (L : ℕ) : ∃ B, 0<L → PropAt L B := by
    refine ⟨(R*(1+exp (c*(2*L))))*(2*L),?_⟩
    intro hL P Q hp T ht hT
    obtain ⟨mi,cap⟩ := rms L hL P Q hp T ht
    rw [mul_div_cancel_right₀ _ (by positivity : 2*(L:ℝ)≠0)]
    exact (abs_mean_le_rms mi).trans (cap.trans (mul_le_mul_of_nonneg_left (add_le_add_right hT _) hR))
  obtain ⟨B,hB,all⟩ := fill_widths (P:=PropAt) large weak (fun L _ _ _ h bound P Q hp T ht hT =>
    (bound P Q hp T ht hT).trans (div_le_div_of_nonneg_right h (by positivity)))
  exact ⟨c,B,hc,hB,all⟩

/-- Uniform unconditional frozen endpoint bound at every positive width.
The polynomial all-seed estimate covers the finite initial width range. -/
theorem frozen_endpoint_all {N : ℕ} (hn : 3≤N) (hodd : Odd N) (y : Fin N → ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℕ, 0<L → ∀ P Q : Branch L, Physical .frozen y P Q →
      |shortfall .frozen y P Q none|≤C/(2*L) := by
  obtain ⟨C,_,large⟩ := frozen_endpoint hn hodd y
  obtain ⟨K,_,rms⟩ := FrozenEndpointMoment.endpoint_contrast_rms (by omega : 0<N) y
  let PropAt (L : ℕ) (B : ℝ) := ∀ P Q : Branch L, Physical .frozen y P Q →
    |shortfall .frozen y P Q none|≤B/(2*L)
  have weak (L : ℕ) : ∃ B, 0<L → PropAt L B := by
    refine ⟨(K*(L:ℝ)^38)*(2*L),?_⟩
    intro hL P Q hp
    obtain ⟨mi,cap⟩ := rms L hL P Q hp
    rw [mul_div_cancel_right₀ _ (by positivity : 2*(L:ℝ)≠0)]
    exact (abs_mean_le_rms mi).trans cap
  exact fill_widths (P:=PropAt) large weak (fun L _ _ _ h bound P Q hp =>
    (bound P Q hp).trans (div_le_div_of_nonneg_right h (by positivity)))

end CircleFiniteWidth.SmoothBiasTheorem
