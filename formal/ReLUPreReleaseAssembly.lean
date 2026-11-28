module
public import ReLUPreReleaseReduction
public import ReLUSplitEvent
public import ReLUPreReleaseError
import all SmoothBias
import all ReLUPhysicalRoots
import all ReLUPreReleaseFaces
import all ReLUPreRelease
import all ReLUResonanceProbability
import Mathlib.Tactic

/-! Probability assembly for the physical three-node residual fluctuation.
All errors may depend on the same original Gaussian seed. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
namespace CircleFiniteWidth.ReLUPreReleaseAssembly
open ReLUExperiment ReLUPreRelease ReLUPreReleaseFaces ReLUUniformTracking ReLUMirroredLocalization
open ReLUPhysicalRoots (kick_eq fluctuationError)
open ReLUPreReleaseReduction

theorem markov_on {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {G : Set Ω} (mg : MeasurableSet G) {X : Ω→ℝ} (hi : IntegrableOn (fun z => |X z|) G μ)
    {δ : ℝ} (hd : 0<δ) :
    μ.real {z | δ < |X z|} ≤ μ.real Gᶜ+(∫ z in G, |X z| ∂μ)/δ := by
  let U := {z : Ω | δ ≤ |X z|}
  have sub : {z | δ < |X z|} ⊆ Gᶜ∪(U∩G) := by
    intro z hz;by_cases h : z∈G
    · exact Or.inr ⟨(show δ < |X z| from hz).le,h⟩
    · exact Or.inl h
  apply (measureReal_mono (μ:=μ) sub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl _))
  have same : (μ.restrict G).real U= μ.real (U∩G) := by
    simp only [measureReal_def,Measure.restrict_apply' mg]
  rw [←same,le_div_iff₀ hd,mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => abs_nonneg (X z)) hi δ

theorem vanish_of_restricted_l1 (G : (L : ℕ)→Set (Sample L)) (X : (L : ℕ)→Sample L→ℝ)
    (mg : ∀ᶠ L : ℕ in atTop, MeasurableSet (G L))
    (rare : Tendsto (fun L => (law L).real (G L)ᶜ) atTop (𝓝 0))
    (hi : ∀ᶠ L : ℕ in atTop, IntegrableOn (fun z => |X L z|) (G L) (law L))
    (van : Tendsto (fun L => ∫ z in G L, |X L z| ∂law L) atTop (𝓝 0))
    {δ : ℝ} (hd : 0<δ) :
    Tendsto (fun L => (law L).real {z | δ < |X L z|}) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg))
    ((mg.and hi).mono (fun L h => markov_on (law L) h.1 h.2 hd))
  simpa only [zero_div,add_zero] using rare.add (van.div_const δ)

def remainder {L : ℕ} (Z : Trajectories L) (S : Sample L→ℝ) (z : Sample L) :=
  widthRoot L*(dynamicTerm z Z false T+S z)

theorem fluctuation_parts (Z : (L : ℕ)→Trajectories L) (P : ∀ L,Physical target (Z L))
    (S : (L : ℕ)→Sample L→ℝ)
    (vR : ∀ ε : ℝ, 0<ε → Tendsto (fun L => (law L).real {z | ε < |remainder (Z L) (S L) z|}) atTop (𝓝 0))
    (iS : ∀ᶠ L : ℕ in atTop, Integrable (fun z => |widthRoot L*S L z|) (law L))
    (vS : Tendsto (fun L => ∫ z,|widthRoot L*S L z| ∂law L) atTop (𝓝 0))
    {δ : ℝ} (hd : 0<δ) :
    Tendsto (fun L => (law L).real {z | δ < |fluctuationError (Z L) z|}) atTop (𝓝 0) := by
  let η := δ/3
  have hn : 0<η := by dsimp [η];positivity
  have a := vR η hn
  have b := vanish_of_restricted_l1 (fun L => (univ : Set (Sample L))) (fun L z => widthRoot L*S L z)
    (Eventually.of_forall fun _ => MeasurableSet.univ) (by simp) (by simpa using iS) (by simpa using vS) hn
  have c := quadratic_vanish Z P hn
  let A := fun L => {z : Sample L | η < |remainder (Z L) (S L) z|}
  let B := fun L => {z : Sample L | η < |widthRoot L*S L z|}
  let C := fun L => {z : Sample L | η < |widthRoot L*quadraticTerm z (Z L) false T|}
  have cap (L) : (law L).real {z | δ < |fluctuationError (Z L) z|} ≤
      (law L).real (A L)+(law L).real (B L)+(law L).real (C L) := by
    have sub : {z : Sample L | δ < |fluctuationError (Z L) z|} ⊆ (A L∪B L)∪C L := by
      intro z hz
      by_contra bad
      simp only [Set.mem_union,not_or] at bad
      have x : |remainder (Z L) (S L) z|≤η := le_of_not_gt bad.1.1
      have y : |widthRoot L*S L z|≤η := le_of_not_gt bad.1.2
      have w : |widthRoot L*quadraticTerm z (Z L) false T|≤η := le_of_not_gt bad.2
      have form : fluctuationError (Z L) z = remainder (Z L) (S L) z-widthRoot L*S L z+
            widthRoot L*quadraticTerm z (Z L) false T := by
        unfold fluctuationError remainder
        rw [kick_eq,show ReLUPhysicalRoots.T=ReLUPreReleaseFaces.T from rfl]
        simp only [div_eq_mul_inv,one_mul,inv_inv];ring
      have bd := (abs_add_le (remainder (Z L) (S L) z-widthRoot L*S L z) (widthRoot L*quadraticTerm z (Z L) false T)).trans
        (add_le_add (abs_sub _ _) le_rfl)
      change δ < |fluctuationError (Z L) z| at hz
      rw [form] at hz
      exact hz.not_ge (bd.trans (by dsimp only [η] at x y w;linarith only [x,y,w]))
    exact (measureReal_mono (μ:=law L) sub).trans ((measureReal_union_le ..).trans (add_le_add (measureReal_union_le ..) le_rfl))
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall cap)
  change Tendsto (fun L => (law L).real (C L)) atTop (𝓝 0) at c
  simpa only [add_zero] using (a.add b).add c

end CircleFiniteWidth.ReLUPreReleaseAssembly
