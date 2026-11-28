module
public import ReLUResonance
public import ReLUErlang
import all ReLUResonance
import all ReLUErlang
import all SmoothStaticAtom
import all SmoothCoercivity
import Mathlib.Tactic

/-! Disintegrating the empirical initial-Gram statistic by hidden coordinates
and then by the readouts outside a selected one-active-node sector. -/
@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Real MirrorParity
open CircleFiniteWidth.ReLUResonance CircleFiniteWidth.ReLUErlang
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.SmoothStaticAtom
namespace CircleFiniteWidth.ReLUConditional

theorem measurable_influence {a b : ℝ} (hab : b<a) (τ : ℝ) : Measurable (influence a b τ) := by
  let T := zeroTime a b
  have mh (i : Fin 3) : Measurable (fun pt : Param × ℝ =>
      atomAction τ pt.1 (modes a b pt.2) i) := by
    unfold atomAction modes
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro j _
    exact (raw_measurable .frozen τ measurable_fst measurable_const measurable_const).mul (by fun_prop)
  have mf : Measurable (fun pt : Param × ℝ => exp (-b*(T-pt.2))*
      (atomAction τ pt.1 (modes a b pt.2) 1-atomAction τ pt.1 (modes a b pt.2) 2)) :=
    (by fun_prop : Measurable (fun pt : Param × ℝ => exp (-b*(T-pt.2)))).mul ((mh 1).sub (mh 2))
  unfold influence
  simp_rw [intervalIntegral.integral_of_le (time_pos hab).le]
  exact (mf.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 T))).measurable.neg

theorem measurable_projection {L : ℕ} {a b : ℝ} (hab : b<a) (τ ε : ℝ) :
    Measurable (@staticProjection L a b τ ε) := by
  unfold staticProjection
  exact (Finset.measurable_sum _ (fun j _ => (measurable_influence hab τ).comp (measurable_pi_apply j))).div_const _

def bound (n : ℕ) (c δ : ℝ) :=
  ENNReal.ofReal (1/(2*sqrt (2*π*n))) * ENNReal.ofReal (2*δ/c)

/-- Conditional small-ball bound, uniform over all fixed hidden coordinates
and every measurable choice of the outside readouts' statistic. -/
theorem readouts_given_hidden {L n : ℕ} (S : Finset (Fin L)) (hn : 0<n)
    (hcard : S.card=2*(n+1)) {a b τ ε : ℝ} (hab : b<a) (hτ : 0<τ) (hε : 0<ε)
    (hL : 0<L) (w : Fin L → Plane) (hs : ∀ j∈S, sector 1 (w j)) (δ : ℝ) :
    reads (Fin L) {A | |staticProjection a b τ ε (fun j => (A j,w j))|≤δ} ≤
    bound n (-driveIntegral a b*τ/(3*(L:ℝ)*ε)) δ := by
  classical
  let c := -driveIntegral a b*τ/(3*(L:ℝ)*ε)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin L => ℝ) (fun j => j∈S)
  let D (out : {j : Fin L // j∉S} → ℝ) := staticProjection a b τ ε (fun j =>
    (if h:j∈S then 0 else out ⟨j,h⟩,w j))
  have hD : Measurable D := by
    apply (measurable_projection hab τ ε).comp
    apply Measurable.of_eval;intro j
    by_cases hj : j∈S
    · simp only [dite_eq_left hj];fun_prop
    · simp only [dite_eq_right hj];fun_prop
  have splitLaw : MeasurePreserving e (reads (Fin L)) ((reads {j : Fin L // j∈S}).prod
      (reads {j : Fin L // j∉S})) :=
    by
      unfold reads e
      convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin L => gaussianReal 0 1) (fun j => j∈S) using 1
      congr! 3
  have eqst (A : Fin L → ℝ) :
      staticProjection a b τ ε (fun j => (A j,w j)) = D (e A).2+c*squares (e A).1 := by
    rw [static_affine S a b τ ε w A hs]
    congr 1
    congr 1
    change (∑ j∈S, (A j)^2)=∑ j : {j : Fin L // j∈S}, (A j.val)^2
    exact (Finset.sum_attach S (fun j => (A j)^2)).symm
  have ms : MeasurableSet {x : ({j : Fin L // j∈S}→ℝ) × ({j : Fin L // j∉S}→ℝ) |
      |D x.2+c*squares x.1|≤δ} := by
    unfold squares;apply measurableSet_le _ measurable_const;fun_prop
  simp_rw [eqst]
  change reads (Fin L) (e ⁻¹' {x | |D x.2+c*squares x.1|≤δ}) ≤ _
  rw [splitLaw.measure_preimage ms.nullMeasurableSet]
  let : IsProbabilityMeasure (reads {j : Fin L // j∉S}) := (inferInstance : IsProbabilityMeasure (Measure.pi _))
  exact independent_offset_bound _ D hD hn (by simpa using hcard) c δ (common_coefficient_positive hL hab hτ hε)

end CircleFiniteWidth.ReLUConditional
