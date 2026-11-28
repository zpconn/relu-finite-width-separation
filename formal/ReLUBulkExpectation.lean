module
public import ReLURadialBulk
public import ReLUFaceOrientation
public import ReLUCutoff
public import ReLUUniformTracking
import all CircleTangentDrift
import all CircleEscape
import all CircleFlowPath
import all ReLURadialAtom
import all ReLURadialBulk
import all ReLUCutoff
import all ReLURadialMajorant
import all ReLUTubeProbability
import all MirrorParity
import all SmoothStaticTaylor
import all SmoothReadout
import all SmoothEnergy
import Mathlib.Tactic

/-! Expected magnitude of the errors outside the singleton-face gate terms.
All width averages are over the independent mirrored pairs of the physical
sample law. -/
@[expose] public section
noncomputable section
open Classical Real Set MeasureTheory Filter MirrorParity CircleFlowPath CircleTangentDrift
open CircleFiniteWidth.ReLUTubeProbability CircleFiniteWidth.ReLUExperiment
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.MirroredMoments
namespace CircleFiniteWidth.ReLUBulkExpectation

/-- Subset of grid nodes in the centered displacement tubes of a single draw. -/
def marked {N : ℕ} (x : Fin N→Plane) (ρ : ℝ) (p : Param) : Finset (Fin N) :=
  Finset.univ.filter fun i => p∈tube ρ (x i)

def singleCost {N : ℕ} (x : Fin N→Plane) (ρ : ℝ) (p : Param) :=
  ∑ i, (tube ρ (x i)).indicator energy p

def doubleCost {N : ℕ} (x : Fin N→Plane) (ρ : ℝ) (p : Param) :=
  ∑ i, ∑ j∈Finset.univ.erase i, (tube ρ (x i) ∩ tube ρ (x j)).indicator energy p

theorem positiveSingle {N : ℕ} (x : Fin N→Plane) (ρ : ℝ) (p : Param) :
    0 ≤ singleCost x ρ p := Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => energy_nonneg _) p

theorem positiveDouble {N : ℕ} (x : Fin N→Plane) (ρ : ℝ) (p : Param) :
    0 ≤ doubleCost x ρ p := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => energy_nonneg _) p

theorem cover_single {N : ℕ} {x : Fin N→Plane} {ρ : ℝ} {p : Param} (m : (marked x ρ p).Nonempty) :
    energy p ≤ singleCost x ρ p := by
  obtain ⟨i,hi⟩ := m
  have e : p∈tube ρ (x i) := (Finset.mem_filter.mp hi).2
  simpa only [singleCost,indicator_of_mem e] using Finset.single_le_sum (s:=Finset.univ)
    (f:=fun l => (tube ρ (x l)).indicator energy p) (fun _ _ => indicator_nonneg (fun _ _ => energy_nonneg _) p) (Finset.mem_univ i)

theorem cover_double {N : ℕ} {x : Fin N→Plane} {ρ : ℝ} {p : Param} (m : 1 < (marked x ρ p).card) :
    energy p ≤ doubleCost x ρ p := by
  obtain ⟨i,hi,j,hj,neq⟩ := Finset.one_lt_card.mp m
  have e : p∈tube ρ (x i) ∩ tube ρ (x j) := ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩
  let f := fun k l : Fin N => (tube ρ (x k) ∩ tube ρ (x l)).indicator energy p
  have nn (k l) : 0 ≤ f k l := indicator_nonneg (fun _ _ => energy_nonneg _) p
  have h₁ := Finset.single_le_sum (f:=f i) (fun l _ => nn i l) (Finset.mem_erase.mpr ⟨Ne.symm neq,Finset.mem_univ j⟩)
  have h₂ := Finset.single_le_sum (s:=Finset.univ) (f:=fun k => ∑ l∈Finset.univ.erase k, f k l)
    (fun k _ => Finset.sum_nonneg (fun l _ => nn k l)) (Finset.mem_univ i)
  exact (indicator_of_mem e energy).symm.le.trans (h₁.trans h₂)

private theorem energy_int : Integrable energy gaussianParam := by simpa using energy_pow_integrable 1

theorem single_integrable {N : ℕ} (x : Fin N→Plane) (ρ : ℝ) :
    Integrable (singleCost x ρ) gaussianParam := integrable_finsetSum _ fun i _ => energy_int.indicator (measurable_tube ρ (x i))

theorem double_integrable {N : ℕ} (x : Fin N→Plane) (ρ : ℝ) :
    Integrable (doubleCost x ρ) gaussianParam := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      energy_int.indicator ((measurable_tube ρ (x i)).inter (measurable_tube ρ (x j)))

theorem single_mean {N : ℕ} {ρ : ℝ} (hp : 0 ≤ ρ) (hu : ρ ≤ 1) :
    (∫ p, singleCost (circleInput N) ρ p ∂gaussianParam) = N*ρ*∫ p, energy p ∂gaussianParam := by
  rw [show singleCost (circleInput N) ρ = fun p => ∑ i, (tube ρ (circleInput N i)).indicator energy p from rfl,
    integral_finsetSum _ fun i _ => energy_int.indicator (measurable_tube ρ _)]
  have eq (i : Fin N) : (∫ p, (tube ρ (circleInput N i)).indicator energy p ∂gaussianParam) = ρ*∫ p, energy p ∂gaussianParam := by
    rw [integral_indicator (measurable_tube _ _)]
    have hx : (circleInput N i).1^2+(circleInput N i).2^2=1 := by
      change cos (CircleFiniteMesh.angle N i)^2+sin (CircleFiniteMesh.angle N i)^2=1;exact cos_sq_add_sin_sq _
    simpa only [pow_one] using one_face 1 hp hu _ hx
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

theorem double_mean {N : ℕ} (ho : Odd N) :
    ∃ C : ℝ, 0<C ∧ ∀ ρ>0, C*ρ^2 ≤ 1 →
      (∫ p, doubleCost (circleInput N) ρ p ∂gaussianParam) ≤ (N:ℝ)^2*C*ρ^2*∫ p, energy p ∂gaussianParam := by
  have ex (i j : Fin N) : ∃ c : ℝ, 0<c ∧ ∀ ρ>0, c*ρ^2 ≤ 1 → i≠j →
      (∫ p in tube ρ (circleInput N i)∩tube ρ (circleInput N j), energy p ∂gaussianParam) ≤ c*ρ^2*∫ p, energy p ∂gaussianParam := by
    by_cases h : i=j
    · exact ⟨1,by norm_num,fun _ _ _ h' => (h' h).elim⟩
    · obtain ⟨c,hc,hb⟩ := grid_two_faces ho h 1
      exact ⟨c,hc,fun ρ hp small _ => by change (∫ p in tube ρ (circleGrid N i)∩tube ρ (circleGrid N j), energy p ∂gaussianParam) ≤ _;simpa only [pow_one] using hb ρ hp small⟩
  choose c cp cb using ex
  let C := 1+∑ i, ∑ j, c i j
  have Cpos : 0<C := by dsimp [C];linarith [Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => ∑ j, c i j) (fun i _ => Finset.sum_nonneg (fun j _ => (cp i j).le))]
  have le (i j) : c i j ≤ C := by
    have h₁ := Finset.single_le_sum (s:=Finset.univ) (fun l _ => (cp i l).le) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (s:=Finset.univ) (f:=fun x => ∑ l, c x l)
      (fun x _ => Finset.sum_nonneg (fun l _ => (cp x l).le)) (Finset.mem_univ i)
    dsimp only [C];linarith
  refine ⟨C,Cpos,fun ρ hp small => ?_⟩
  let f := fun i j : Fin N => (tube ρ (circleInput N i)∩tube ρ (circleInput N j)).indicator energy
  have fi (i j) : Integrable (f i j) gaussianParam := energy_int.indicator ((measurable_tube _ _).inter (measurable_tube _ _))
  change (∫ p, ∑ i, ∑ j∈Finset.univ.erase i, f i j p ∂gaussianParam) ≤ _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => fi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => fi _ j)]
  let A := C*ρ^2*(∫ p, energy p ∂gaussianParam)
  have pos : 0 ≤ A := mul_nonneg (mul_nonneg Cpos.le (sq_nonneg _)) (integral_nonneg energy_nonneg)
  have hb (i j : Fin N) (ne : i≠j) : (∫ p, f i j p ∂gaussianParam) ≤ A := by
    dsimp only [f]
    rw [integral_indicator ((measurable_tube _ _).inter (measurable_tube _ _))]
    have cl := mul_le_mul_of_nonneg_right (le i j) (sq_nonneg ρ)
    exact (cb i j ρ hp (cl.trans small) ne).trans (mul_le_mul_of_nonneg_right cl (integral_nonneg energy_nonneg))
  calc
    _ ≤ ∑ i : Fin N, ∑ _j : Fin N, A := Finset.sum_le_sum (fun i _ =>
      (Finset.sum_le_sum (fun j hj => hb i j (Ne.symm (Finset.ne_of_mem_erase hj)))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => pos)))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,A];ring

/-- Lift a nonnegative initial-mark majorant to the actual, restricted sampling
law. Correlation between the event or training function and the marked particle
does not affect this estimate. -/
theorem mean_majorant {L : ℕ} (hL : 0 < L) (G : Set (Sample L)) {F : Sample L→ℝ} {A : Param→ℝ}
    (ma : AEStronglyMeasurable F ((law L).restrict G)) (ai : Integrable A gaussianParam) (an : ∀p, 0 ≤ A p)
    (b : ∀ᵐ z ∂(law L).restrict G, |F z| ≤ CircleSmoothStatic.empirical A z) :
    IntegrableOn F G (law L) ∧ (∫ z in G, |F z| ∂law L) ≤ ∫ p, A p ∂gaussianParam := by
  have e := CircleSmoothStatic.empirical_integrable (L:=L) gaussianParam ai
  have en (z : Sample L) : 0 ≤ CircleSmoothStatic.empirical A z :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => an (z j)))
  have int := e.integrableOn.mono' ma b
  refine ⟨int,(integral_mono_ae int.abs e.integrableOn b).trans ?_⟩
  rw [←CircleSmoothStatic.empirical_mean gaussianParam hL ai]
  exact setIntegral_le_integral e (ae_of_all _ en)

end CircleFiniteWidth.ReLUBulkExpectation
