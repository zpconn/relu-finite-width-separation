module
public import ReLUFacePrimitive
public import ReLUTubeProbability
import all CircleTangentDrift
import all CircleFlowPath
import all ClarkeKink
import Mathlib.Tactic

/-! Extraction of the moving training gates directly from an actual tangent
atom and its contraction against the uniform output row and the residual. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter CircleFlowPath CircleTangentDrift
open CircleFiniteWidth.ReLUFacePrimitive
namespace CircleFiniteWidth.ReLUFaceContraction

/-- The only order-one change of an individual grid tangent atom is the
change in the product of its two actual gates. All other terms are bounded
by a first-order displacement times the squared initial neuron length. -/
theorem gate_remainder {m : ℕ} {z₀ z : State m} {x y : Plane} {ρ : ℝ}
    (j : Fin m) (τ : ℝ) (hp : 0≤ρ) (hx : UnitInput x) (hy : UnitInput y) (tube : Tube ρ z₀ z)
    (s t s₀ t₀ : Fin m→ℝ) (hs : Admissible (pre z j x) (s j)) (ht : Admissible (pre z j y) (t j)) :
    |(atom τ z z x y s t j-atom τ z₀ z₀ x y s₀ t₀ j)-
      τ*(z₀ (j,0))^2*dot x y*(s j*t j-s₀ j*t₀ j)|≤(1+|τ|)*(2*ρ+ρ^2)*(length z₀ j)^2 := by
  let L := length z₀ j
  let B := (2*ρ+ρ^2)*L^2
  have nL : 0≤L := sqrt_nonneg _
  have nB : 0≤B := by dsimp [B];positivity
  have fm (u : Plane) (hu : UnitInput u) := (relu_motion (pre z j u) (pre z₀ j u)).trans (pre_motion _ _ _ _ hu tube)
  have fb (u : Plane) (hu : UnitInput u) : |max (pre z₀ j u) 0|≤L := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (pre_bound _ _ _ hu)) nL
  have f := product_motion nL hp (fm x hx) (fm y hy) (fb x hx) (fb y hy)
  have wm := (readout_bound (z-z₀) j).trans (tube j)
  have wt := product_motion nL hp wm wm (readout_bound z₀ j) (readout_bound z₀ j)
  have active : |s j*t j|≤1 := by
    rw [abs_of_nonneg (mul_nonneg hs.1 ht.1)]
    exact (mul_le_mul hs.2.1 ht.2.1 ht.1 zero_le_one).trans_eq (one_mul _)
  let w := z (j,0)*z (j,0)-z₀ (j,0)*z₀ (j,0)
  let F := max (pre z j x) 0*max (pre z j y) 0-max (pre z₀ j x) 0*max (pre z₀ j y) 0
  rw [show (atom τ z z x y s t j-atom τ z₀ z₀ x y s₀ t₀ j)-_ = F+τ*(w*(s j*t j)*dot x y) by unfold atom F w;ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (w*_),abs_mul w]
  have hw := mul_le_mul wt active (abs_nonneg _) nB
  rw [mul_one] at hw
  have hw' := mul_le_mul hw (dot_bound hx hy) (abs_nonneg _) nB
  rw [mul_one] at hw'
  exact (add_le_add f (mul_le_mul_of_nonneg_left hw' (abs_nonneg τ))).trans_eq (by dsimp only [L];ring)

private lemma dot_symm (x y : Plane) : CircleStrataDynamics.dot x y=CircleStrataDynamics.dot y x := by
  unfold CircleStrataDynamics.dot;ring

/-- Exact finite-dimensional contraction of the single gate change. The self
term contributes a gate square even for a fractional Clarke gate. -/
theorem single_face {N : ℕ} (x : Fin N→Plane) (i : Fin N) (g h r : Fin N→ℝ)
    (stable : ∀ l, l≠i → g l=h l) (unit : CircleStrataDynamics.dot (x i) (x i)=1) :
    ((∑ k, ∑ l, (g k*g l-h k*h l)*CircleStrataDynamics.dot (x k) (x l)*r l)/N) =
      (g i-h i)*(-ambient x i h r+(r i/N)*∑ k∈Finset.univ.erase i, h k*CircleStrataDynamics.dot (x k) (x i))+
      (g i^2-h i^2)*(r i/N) := by
  let n := Finset.univ.erase i
  have off (k) (hk : k∈n) : (∑ l, (g k*g l-h k*h l)*CircleStrataDynamics.dot (x k) (x l)*r l)=
      h k*(g i-h i)*CircleStrataDynamics.dot (x k) (x i)*r i := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have a : ∑ l∈n, (g k*g l-h k*h l)*CircleStrataDynamics.dot (x k) (x l)*r l=0 := by
      apply Finset.sum_eq_zero
      intro l hl
      simp [stable k (Finset.ne_of_mem_erase hk),stable l (Finset.ne_of_mem_erase hl)]
    rw [show Finset.univ.erase i=n from rfl,a,stable k (Finset.ne_of_mem_erase hk)];ring
  have row : (∑ l∈n, (g i*g l-h i*h l)*CircleStrataDynamics.dot (x i) (x l)*r l)=
     (g i-h i)*∑ l∈n, r l*(h l*CircleStrataDynamics.dot (x l) (x i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [stable l (Finset.ne_of_mem_erase hl),dot_symm (x i) (x l)];ring
  have others : (∑ k∈n, ∑ l, (g k*g l-h k*h l)*CircleStrataDynamics.dot (x k) (x l)*r l)=
      ((g i-h i)*r i)*∑ k∈n, h k*CircleStrataDynamics.dot (x k) (x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [off k hk];ring
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),show Finset.univ.erase i=n from rfl,others,
    ←Finset.sum_erase_add (s:=Finset.univ) (fun l => (g i*g l-h i*h l)*CircleStrataDynamics.dot (x i) (x l)*r l) (Finset.mem_univ i)]
  rw [show Finset.univ.erase i=n from rfl,row,unit]
  unfold ambient
  dsimp only [n]
  ring

/-- Adding both mirror gates gives precisely the scalar projected primitive.
The unweighted off-self cosine sum is the exact odd-grid half sum at either
orientation of the marked face. -/
theorem paired_face {N : ℕ} (x : Fin N→Plane) (i : Fin N) (g k h r : Fin N→ℝ)
    (sg : ∀ l, l≠i → g l=h l) (sk : ∀ l, l≠i → k l=h l)
    (unit : CircleStrataDynamics.dot (x i) (x i)=1)
    (half : (∑ l∈Finset.univ.erase i, h l*CircleStrataDynamics.dot (x l) (x i)) = -(1/2:ℝ)) :
    let G := fun a : Fin N→ℝ => (∑ u, ∑ v, (a u*a v-h u*h v)*CircleStrataDynamics.dot (x u) (x v)*r v)/N
    G g+G k=CircleKink.projectedFace (ambient x i h r) (-r i/N) (g i+k i-2*h i) (g i^2+k i^2-2*h i^2) := by
  intro G
  dsimp only [G]
  rw [single_face x i g h r sg unit,single_face x i k h r sk unit,half]
  unfold CircleKink.projectedFace
  ring

end CircleFiniteWidth.ReLUFaceContraction
