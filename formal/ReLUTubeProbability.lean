module
public import SmoothReadout
public import CircleUniformMargins
public import SmoothStaticTaylor
import all CircleInitializationConcentration
import all CircleGaussianMargin
import all CircleUniformMargins
import all MirrorParity
import all SmoothCoercivity
import Mathlib.Tactic

/-! Gaussian geometry of the changing gates in the paired ReLU network. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real MirrorParity
open CircleInitializationConcentration CircleFiniteWidth.SmoothCoercivity
namespace CircleFiniteWidth.ReLUTubeProbability

/-- Squared Euclidean size of a single Gaussian readout and its hidden pair. -/
@[expose] def energy (p : Param) := p.1^2+(p.2.1^2+p.2.2^2)

theorem energy_nonneg (p : Param) : 0 ≤ energy p := by unfold energy; positivity

/-- Tube of initial neurons capable of changing the gate in direction x. -/
def tube (ρ : ℝ) (x : Plane) : Set Param := {p | |dot x p.2| ≤ ρ * √(energy p)}

theorem measurable_tube (ρ : ℝ) (x : Plane) : MeasurableSet (tube ρ x) := by
  unfold tube dot energy
  apply measurableSet_le <;> fun_prop

theorem energy_pow_integrable (k : ℕ) : Integrable (fun p => energy p^k) gaussianParam := by
  apply (FrozenPopulation.split_law.integrable_comp_emb FrozenPopulation.split.measurableEmbedding).1
  simpa [FrozenPopulation.split_apply,energy,atomEnergy,add_assoc,Function.comp_def] using
    CircleInitializationConcentration.energy_pow_integrable k

/-- Exact weighted one-face probability. It includes the zeroth moment. -/
theorem one_face (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1) (x : Plane)
    (hx : x.1^2 + x.2^2 = 1) :
    (∫ p in tube ρ x, energy p^k ∂gaussianParam) = ρ * ∫ p, energy p^k ∂gaussianParam := by
  rw [← integral_indicator (measurable_tube ρ x),
    ← FrozenPopulation.split_law.integral_comp' (f := FrozenPopulation.split),
    ← FrozenPopulation.split_law.integral_comp' (f := FrozenPopulation.split) (fun p => energy p^k)]
  simpa [tube,energy,dot,Set.indicator,CircleGaussianMargin.mark,FrozenPopulation.split_apply,
    atomEnergy,add_assoc,mul_comm] using marked_energy ρ k hρ hu x hx

/-- Two independent face normals bound the total squared hidden length by
K times the squared errors in their two projections. -/
theorem coordinate_bound {x y : Plane} (h : x.1*y.2-y.1*x.2 ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : Plane, w.1^2+w.2^2 ≤ K*((dot x w)^2+(dot y w)^2) := by
  let d := x.1*y.2-y.1*x.2
  have hpos : 0<d^2 := sq_pos_of_ne_zero h
  let S := 1+x.1^2+x.2^2+y.1^2+y.2^2
  have hs : 0 < S := by dsimp [S]; positivity
  refine ⟨2*S/d^2,by positivity,fun w => ?_⟩
  let X := dot x w
  let Y := dot y w
  have first : d*w.1=y.2*X-x.2*Y := by unfold d X Y dot; ring
  have second : d*w.2=x.1*Y-y.1*X := by unfold d X Y dot; ring
  have b₁ : (d*w.1)^2 ≤ 2*(y.2^2*X^2+x.2^2*Y^2) := by
    rw [first]; nlinarith only [sq_nonneg (y.2*X+x.2*Y)]
  have b₂ : (d*w.2)^2 ≤ 2*(x.1^2*Y^2+y.1^2*X^2) := by
    rw [second]; nlinarith only [sq_nonneg (x.1*Y+y.1*X)]
  have bx : y.2^2+y.1^2 ≤ S := by dsimp [S]; nlinarith [sq_nonneg x.1,sq_nonneg x.2]
  have by' : x.1^2+x.2^2 ≤ S := by dsimp [S]; nlinarith [sq_nonneg y.1,sq_nonneg y.2]
  change _ ≤ (2*S/d^2)*(X^2+Y^2)
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos]
  nlinarith only [b₁,b₂,mul_le_mul_of_nonneg_right bx (sq_nonneg X),
    mul_le_mul_of_nonneg_right by' (sq_nonneg Y)]

/-- The squared total length can lie near the readout axis on a two-face
intersection. The exact axial spherical-band probability bounds the two caps. -/
theorem two_faces {x y : Plane} (h : x.1*y.2-y.1*x.2 ≠ 0) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → C*ρ^2 ≤ 1 →
      (∫ p in tube ρ x ∩ tube ρ y, energy p^k ∂gaussianParam) ≤
        C*ρ^2 * ∫ p, energy p^k ∂gaussianParam := by
  obtain ⟨K,hK,hbound⟩ := coordinate_bound h
  refine ⟨4*K,by positivity,fun ρ hρ hu => ?_⟩
  let t := 1-(4*K)*ρ^2
  have ht : 0 ≤ t := sub_nonneg.mpr hu
  have ht' : t < 1 := by dsimp [t]; nlinarith [mul_pos hK (sq_pos_of_pos hρ)]
  let B : Set Param := {p | |p.1| ≤ t*√(energy p)}
  have mb : MeasurableSet B := by dsimp [B,energy]; apply measurableSet_le <;> fun_prop
  have mark := CircleGaussianMargin.aligned_energy_mark t k ht ht'.le
  change (∫ p, (if |p.1| ≤ t*√(energy p) then energy p^k else 0) ∂gaussianParam) =
    t*(∫ p, energy p^k ∂gaussianParam) at mark
  have band : (∫ p in B, energy p^k ∂gaussianParam) = t * ∫ p, energy p^k ∂gaussianParam := by
    rw [← integral_indicator mb]; exact mark
  have hnull : ∀ᵐ p ∂gaussianParam, p.1 ≠ 0 := by
    have := nullSingletonClass_gaussianReal (by norm_num : (1 : NNReal) ≠ 0) (μ:=0)
    have h₀ : ∀ᵐ a ∂gaussianReal 0 1, a ≠ 0 := by rw [ae_iff]; simp
    exact measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually h₀
  have sub : tube ρ x ∩ tube ρ y ≤ᵐ[gaussianParam] Bᶜ := by
    filter_upwards [hnull] with p hp0
    intro hp
    change ¬ |p.1| ≤ t*√(energy p)
    intro ha
    have he : 0 < energy p := by unfold energy; nlinarith [sq_pos_of_ne_zero hp0,sq_nonneg p.2.1,sq_nonneg p.2.2]
    have sqe := Real.sq_sqrt he.le
    have b (z : Plane) (hz : p ∈ tube ρ z) : (dot z p.2)^2 ≤ ρ^2*energy p := by
      change |dot z p.2| ≤ ρ * √(energy p) at hz
      have H := pow_le_pow_left₀ (abs_nonneg _) hz 2
      simpa [mul_pow,sqe] using H
    have hb := (hbound p.2).trans (mul_le_mul_of_nonneg_left (add_le_add (b x hp.1) (b y hp.2)) hK.le)
    have ba : p.1^2 ≤ t^2*energy p := by
      have H := pow_le_pow_left₀ (abs_nonneg p.1) ha 2
      simpa [mul_pow,sqe] using H
    have tsq : t^2 ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht'.le)]
    have hh := ba.trans (mul_le_mul_of_nonneg_right tsq he.le)
    dsimp [t] at hh
    have w := mul_pos (mul_pos hK (sq_pos_of_pos hρ)) he
    have e : p.1^2+(p.2.1^2+p.2.2^2) = energy p := rfl
    nlinarith only [hh,hb,w,e]
  have le := setIntegral_mono_set (μ:=gaussianParam) (energy_pow_integrable k).integrableOn
    (ae_of_all _ (fun p => pow_nonneg (energy_nonneg p) k)) sub
  have total := integral_add_compl mb (energy_pow_integrable k)
  rw [band] at total
  dsimp [t] at total
  linarith

/-- Odd uniform grids contain no pair of antipodal nodes. -/
theorem grid_det_ne {N : ℕ} (ho : Odd N) {i j : Fin N} (hij : i ≠ j) :
    (circleGrid N i).1*(circleGrid N j).2-(circleGrid N j).1*(circleGrid N i).2 ≠ 0 := by
  let a : Fin N → ℝ := fun i => 2*π/N*(i:ℝ)
  have input (l : Fin N) : circleGrid N l = (cos (a l),sin (a l)) := rfl
  rw [input i,input j]
  change cos (a i)*sin (a j)-cos (a j)*sin (a i) ≠ 0
  rw [show cos (a i)*sin (a j)-cos (a j)*sin (a i) = sin (a j-a i) by rw [sin_sub]; ring]
  intro h
  obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp h
  have hn : (0:ℝ)<N := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  dsimp [a] at hk
  field_simp at hk
  have hq : (k:ℝ)*N=2*((j:ℝ)-(i:ℝ)) := by
    exact hk
  have hi : (i:ℝ)<N := by exact_mod_cast i.isLt
  have hj : (j:ℝ)<N := by exact_mod_cast j.isLt
  have hi0 : (0:ℝ) ≤ (i:ℝ) := by positivity
  have hj0 : (0:ℝ) ≤ (j:ℝ) := by positivity
  have lo : (-2:ℝ)<k := by apply (lt_of_mul_lt_mul_right _ hn.le); linarith
  have up : (k:ℝ)<2 := by apply (lt_of_mul_lt_mul_right _ hn.le); linarith
  have loi : -2<k := by exact_mod_cast lo
  have upi : k<2 := by exact_mod_cast up
  have eqz : k*(N:ℤ)=2*((j:ℤ)-(i:ℤ)) := by exact_mod_cast hq
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  obtain ⟨b,hb⟩ := ho
  interval_cases k <;> simp at eqz <;> omega

theorem grid_two_faces {N : ℕ} (ho : Odd N) {i j : Fin N} (hij : i ≠ j) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → C*ρ^2 ≤ 1 →
      (∫ p in tube ρ (circleGrid N i) ∩ tube ρ (circleGrid N j), energy p^k ∂gaussianParam) ≤
        C*ρ^2 * ∫ p, energy p^k ∂gaussianParam :=
  two_faces (grid_det_ne ho hij) k

end CircleFiniteWidth.ReLUTubeProbability
