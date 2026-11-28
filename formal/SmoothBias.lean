module

public import SmoothProblem
public import SmoothBootstrap
public import SmoothStaticTaylor
public import SmoothExceptional
public import FrozenPopulation
import all SmoothBootstrap
import all SmoothStaticTaylor
import all SmoothCoercivity
import all SmoothDuhamel
import all SmoothProblem
import all SmoothStaticAtom
import all MirrorParity
import Mathlib.Tactic

/-! Release observables for the two physical rates, including conditional
endpoints. The signed shortfall is the population-kernel slope minus the
actual mean contrast. Under mirrored initialization the regressor is one. -/
@[expose] public section
noncomputable section
open scoped NNReal Topology
open Filter MeasureTheory Real Set MirrorParity CircleTangentDrift
open CircleSmoothStatic CircleFiniteWidth.SmoothStaticAtom CircleFiniteWidth.SmoothGoodDynamics
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.SmoothKernelMotion
namespace CircleFiniteWidth.SmoothBias

def rate (fast : Bool) : ℝ := if fast then 2 else 1/2

theorem rate_pos (q : Bool) : 0 < rate q := by cases q <;> norm_num [rate]

def paired (N : ℕ) (v : Bool → ℝ) := (N:ℝ)^2*(v false-v true)

def reference {N : ℕ} (M : Model) (y : Fin N → ℝ) (t : Option ℝ) :=
  paired N (fun q => observable (rmsCoordinates y) t (populationAtom N M (rate q)))

abbrev Sample (L : ℕ) := Fin L → Param
abbrev Branch (L : ℕ) := Bool → Sample L → Fin L → ℝ → Param

/-- Paths in both copies of the experiment start at the very same set of
independent Gaussian pair seeds. Fixed-time measurability is in those seeds. -/
structure Physical {N L : ℕ} (M : Model) (y : Fin N → ℝ) (P Q : Branch L) : Prop where
  paths : ∀ q z, Paths M (rate q) z y (P q z) (Q q z)
  pos_meas : ∀ q j t, 0 ≤ t → Measurable (fun z => P q z j t)
  neg_meas : ∀ q j t, 0 ≤ t → Measurable (fun z => Q q z j t)

def observed {L : ℕ} (M : Model) (P Q : Branch L) (z : Sample L) (q : Bool) :
    Option ℝ → ℝ
  | some t => readout M z (P q z) (Q q z) t
  | none => limUnder atTop (readout M z (P q z) (Q q z))

def contrast {L : ℕ} (N : ℕ) (M : Model) (P Q : Branch L) (t : Option ℝ) (z : Sample L) :=
  paired N (fun q => observed M P Q z q t)

def slope {L : ℕ} (N : ℕ) (M : Model) (P Q : Branch L) (t : Option ℝ) :=
  ∫ z, contrast N M P Q t z ∂samples gaussianParam L

def shortfall {N L : ℕ} (M : Model) (y : Fin N → ℝ) (P Q : Branch L) (t : Option ℝ) :=
  reference M y t - slope N M P Q t

def conditionalShortfall {N L : ℕ} (M : Model) (y : Fin N → ℝ) (P Q : Branch L)
    (t : Option ℝ) (G : Set (Sample L)) :=
  reference M y t - (∫ z in G, contrast N M P Q t z ∂samples gaussianParam L)/
    (samples gaussianParam L).real G

/-- A fixed positive Rayleigh gap at both rates. -/
def PopulationGap (N : ℕ) (M : Model) (lam : ℝ) : Prop :=
  ∀ q, CircleSmoothStatic.Coercive lam (populationAtom N M (rate q)).1

theorem frozen_population_gap {N : ℕ} (hn : 3≤N) (ho : Odd N) :
    ∃ lam : ℝ, 0 < lam ∧ PopulationGap N .frozen lam := by
  let _ : NeZero N := ⟨by omega⟩
  have hd : 0 < (π*(N:ℝ))^2 := by exact sq_pos_of_pos (mul_pos pi_pos (by exact_mod_cast (show 0<N by omega)))
  refine ⟨(1/2)/(π*N)^2, by positivity, ?_⟩
  intro q v
  rw [population_gram frozen_growth rate q,frozen_gridEntry]
  have h := (coercive_gridOp_iff _ _).mp (FrozenPopulation.frozen_gap hn ho rate q (rate_pos q).le) v
  have hle : (1/2:ℝ) ≤ rate q := by cases q <;> norm_num [rate]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hd.le) (sq_nonneg _)).trans h

theorem eventual_good {N : ℕ} (hN : 0<N) {M : Model} {D lam : ℝ}
    (hD : 1≤D) (hjets : jets M D) (hl : 0<lam) (gap : PopulationGap N M lam)
    (y : Fin N → ℝ) : SmoothBootstrap.Typical rate (fun p i => M.site p (circleGrid N i)) y lam := by
  let d : ℝ≥0 := ⟨D,zero_le_one.trans hD⟩
  have growth : M.growth d := by
    intro p x hx
    have h := hjets p x ((norm_fst_le x).trans hx) ((norm_snd_le x).trans hx)
    exact ⟨h.zero,h.d1⟩
  have g (q : Bool) : SmoothCoercivity.Coercive
      (population gaussianParam (gridEntry (N:=N) M rate) q) lam := by
    apply (coercive_gridOp_iff _ _).2
    rw [← population_gram growth rate q]
    exact gap q
  cases M with
  | smooth σ hσ =>
    apply SmoothBootstrap.smooth_typical hN rate (fun q => (rate_pos q).le)
      (fun i => smoothSite σ hσ (circleGrid N i)) y (zero_le_one.trans hD) hl _ g
    intro i
    have h := hjets 0 (circleGrid N i) ((norm_fst_le _).trans (grid_unit' N i))
      ((norm_snd_le _).trans (grid_unit' N i))
    exact ⟨h.zero,h.x1.trans hD,h.x2.trans hD,h.d1⟩
  | frozen =>
    apply SmoothBootstrap.frozen_typical hN rate (fun q => (rate_pos q).le) (circleGrid N)
      (fun i => ⟨(norm_fst_le _).trans (grid_unit' N i),(norm_snd_le _).trans (grid_unit' N i)⟩) y hl
    exact g

theorem Path_gap {N L : ℕ} {M : Model} {y : Fin N → ℝ} {P Q : Branch L}
    (h : Physical M y P Q) {z : Sample L} {R : ℕ} {lam : ℝ}
    (hg : SmoothBootstrap.TrainsOn R rate (training M z) y lam z)
    (q : Bool) {t : ℝ} (ht : 0≤t) :
    CircleSmoothStatic.Coercive (lam/4) (gramOp (gridGram (N:=N) M (rate q) z (P q z) (Q q z) t)) := by
  have s := h.paths q z
  have hnorm : 1/sqrt (2*(L:ℝ)) = kick L := by simp [kick]
  have cert := hg q t ht (P q z) (Q q z) s.positive_init s.negative_init
  rw [hnorm] at cert
  have HP := s.positive_ode
  have HQ := s.negative_ode
  have data := cert (fun j u hu => HP j u hu.1) (fun j u hu => HQ j u hu.1)
  exact (data.1 t ⟨ht,le_rfl⟩).2

private theorem query_value_measurable {Ω : Type*} [MeasurableSpace Ω] (M : Model)
    {a : Ω → ℝ} {z p : Ω → Param} (ha : Measurable a) (hz : Measurable z) (hp : Measurable p) :
    Measurable (fun s => (p s).1 * val (M.site (z s) (anglePoint (a s))) (p s).2) := by
  cases M with
  | smooth σ hσ =>
    have c := hσ.continuous
    unfold Model.site smoothSite val anglePoint MirrorParity.dot
    dsimp only
    fun_prop
  | frozen =>
    have g : Measurable (fun s => if 0 < cos (a s)*(z s).2.1 + sin (a s)*(z s).2.2
        then (1:ℝ) else 0) := Measurable.ite
      (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const
    unfold Model.site globalFrozen frozenSite val anglePoint MirrorParity.dot
    dsimp only
    fun_prop

theorem Physical.measurable_readout {N L : ℕ} {M : Model} {y : Fin N → ℝ} {P Q : Branch L}
    (h : Physical M y P Q) (q : Bool) {t : ℝ} (ht : 0≤t) :
    Measurable (fun z => readout M z (P q z) (Q q z) t) := by
  let _ : IsFiniteMeasure angles := by unfold angles; infer_instance
  have part (B : Branch L) (hb : ∀ j, Measurable (fun z => B q z j t)) (j : Fin L) :=
    query_value_measurable M (Ω := Sample L × ℝ) measurable_snd
      ((measurable_pi_apply j).comp measurable_fst) ((hb j).comp measurable_fst)
  have F : Measurable (fun a : Sample L × ℝ => CircleSmoothDuhamel.output (kick L)
      (query M a.1 a.2) (P q a.1) (Q q a.1) t) := by
    unfold CircleSmoothDuhamel.output query
    apply Measurable.const_mul
    exact Finset.measurable_sum _ fun j _ => (part P (fun j => h.pos_meas q j t ht) j).add
      (part Q (fun j => h.neg_meas q j t ht) j)
  exact (F.stronglyMeasurable.integral_prod_right' (ν:=angles)).measurable.const_mul _

end CircleFiniteWidth.SmoothBias
