module
public import ReLUAdaptiveMarks
import all SmoothCoercivity
import all ReLUAdaptiveMarks
import Mathlib.Tactic

/-! Dominated averaging at a fixed unscaled Cartesian neuron. The contribution
of an individual pair may depend on all the other neurons and their trajectories. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter MirrorParity Set
open scoped Topology
namespace CircleFiniteWidth.ReLUCartesianAverage
open ReLUExperiment SmoothCoercivity

def unpack {n : ℕ} (j : Fin (n+1)) : Sample (n+1) ≃ᵐ Param × Sample n :=
  MeasurableEquiv.piFinSuccAbove (fun _ => Param) j

theorem unpack_law {n : ℕ} (j : Fin (n+1)) : MeasurePreserving (unpack j) (law (n+1)) (gaussianParam.prod (law n)) :=
  measurePreserving_piFinSuccAbove (fun _ => gaussianParam) j

@[simp] theorem reinsert {n : ℕ} (j : Fin (n+1)) (p : Param) (z : Sample n) :
    (unpack j).symm (p,z) j=p := by simp [unpack]

theorem average_zero (A : (n : ℕ) → Fin (n+1) → Sample (n+1) → ℝ)
    (meas : ∀ n j, Measurable (A n j)) (B : Param→ℝ) (int : Integrable B gaussianParam)
    (bd : ∀ᵐ p ∂gaussianParam, ∀ n j z, z j=p → |A n j z|≤B p)
    (stable : ∀ᵐ p ∂gaussianParam, ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop, ∀ j z, z j=p → |A n j z|≤δ) :
    Tendsto (fun n : ℕ => ∫ z, (∑ j,A n j z)/((n+1:ℕ):ℝ) ∂law (n+1)) atTop (𝓝 0) := by
  let f := fun (n : ℕ) (j : Fin (n+1)) (p : Param) (z : Sample n) => A n j ((unpack j).symm (p,z))
  let F := fun n (p : Param) => (∑ j, ∫ z, f n j p z ∂law n)/((n+1:ℕ):ℝ)
  have mf (n) (j : Fin (n+1)) : Measurable (Function.uncurry (f n j)) := (meas n j).comp (unpack j).symm.measurable
  have mF (n) : Measurable (F n) := (Finset.measurable_sum _ (fun j _ => (mf n j).stronglyMeasurable.integral_prod_right'.measurable)).div_const _
  have ci (n) (j : Fin (n+1)) : Integrable (Function.uncurry (f n j)) (gaussianParam.prod (law n)) := by
    apply (int.comp_fst (law n)).mono' (mf n j).aestronglyMeasurable
    filter_upwards [(measurePreserving_fst (ν:=law n)).quasiMeasurePreserving.tendsto_ae.eventually bd] with p hp
    exact hp n j _ (reinsert j p.1 p.2)
  have bi {n} {p : Param} {D : ℝ} (h : ∀ j z,z j=p → |A n j z|≤D) : |F n p|≤D := by
    refine ReLUTubeMeasure.average_bound _ (fun j => ?_)
    change ‖∫ z, f n j p z ∂law n‖≤D
    apply (norm_integral_le_integral_norm _).trans
    exact (integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) (integrable_const D)
      (ae_of_all _ (fun z => h j _ (reinsert j p z)))).trans_eq (by simp)
  have lim : ∀ᵐ p ∂gaussianParam, Tendsto (fun n => F n p) atTop (𝓝 0) := by
    filter_upwards [stable] with p hp
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hp (ε/2) (by positivity)] with n hh
    simpa only [Real.dist_eq,sub_zero] using (bi hh).trans_lt (half_lt_self he)
  have cv := tendsto_integral_of_dominated_convergence (μ:=gaussianParam) (F:=F) (f:=fun _ => (0:ℝ))
    B (fun n => (mF n).aestronglyMeasurable) int (fun n => bd.mono (fun p hp => bi (hp n))) lim
  rw [integral_zero] at cv
  apply cv.congr
  intro n
  have ai (j : Fin (n+1)) : Integrable (A n j) (law (n+1)) :=
    ((unpack_law j).symm _).integrable_comp_emb (unpack j).symm.measurableEmbedding |>.mp (ci n j)
  have ac (j : Fin (n+1)) : Integrable (fun p => ∫ z, f n j p z ∂law n) gaussianParam := (ci n j).integral_prod_left
  dsimp only [F]
  rw [integral_div,integral_finsetSum _ (fun j _ => ac j),
      integral_div,integral_finsetSum _ (fun j _ => ai j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (∫ p, ∫ z, Function.uncurry (f n j) (p,z) ∂law n ∂gaussianParam) = _
  rw [←integral_prod _ (ci n j)]
  exact ((unpack_law j).symm _).integral_comp' _

end CircleFiniteWidth.ReLUCartesianAverage
