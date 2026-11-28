module
public import ReLUBulkExpectation
import all ReLUBulk
import all ReLURadialAtom
import all ReLUTubeProbability
import all CircleFlowPath
import all CircleTangentDrift
import all MirrorParity
import Mathlib.Tactic

/-! Train-grid expansion of the live Gram entry after the actual singleton-face
gates are retained. -/
@[expose] public section
noncomputable section
open Classical Real MeasureTheory Set Filter MirrorParity CircleFlowPath CircleTangentDrift
open CircleFiniteWidth.ReLUTubeProbability CircleFiniteWidth.ReLUBulkExpectation
namespace CircleFiniteWidth.ReLUGridExpansion

/-- The leading angular gate product from a single initial training face. -/
def retained {m N : ℕ} (x : Fin N→Plane) (ρ τ : ℝ) (p₀ : State m)
    (u v : Fin N) (g g₀ : Fin N→Fin m→ℝ) (j : Fin m) :=
  if (marked x ρ (ReLUBulk.neuron p₀ j)).card=1 then
    τ*(p₀ (j,0))^2*CircleTangentDrift.dot (x u) (x v)*(g u j*g v j-g₀ u j*g₀ v j) else 0

theorem energy_eq {m : ℕ} (p : State m) (j : Fin m) :
    energy (ReLUBulk.neuron p j)=(length p j)^2 := by rw [length_sq];unfold energy;ring

theorem mem_marked {m N : ℕ} (x : Fin N→Plane) (ρ : ℝ) (p : State m) (j : Fin m) (i : Fin N) :
    i∈marked x ρ (ReLUBulk.neuron p j) ↔ |pre p j (x i)| ≤ ρ*length p j := by
  simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and]
  change |MirrorParity.dot (x i) (ReLUBulk.neuron p j).2| ≤ ρ*√(energy (ReLUBulk.neuron p j)) ↔ _
  rw [energy_eq,Real.sqrt_sq (show 0 ≤ length p j from sqrt_nonneg _)]
  simp [MirrorParity.dot,pre,mul_comm]

private theorem stable_initial {N m : ℕ} (x : Fin N→Plane) (ρ : ℝ) (p : State m) (j k : Fin m)
    (mir : ReLUBulk.neuron p k=reflect (ReLUBulk.neuron p j)) :
    marked x ρ (ReLUBulk.neuron p k)=marked x ρ (ReLUBulk.neuron p j) := by
  obtain ⟨_,len,pre'⟩ := ReLUBulk.mirror_chart x mir
  ext i;rw [mem_marked,mem_marked,len,pre']

/-- Pointwise error of retaining only marks with exactly one training face.
Amplitude changes inside any marked tube have mass proportional to singleCost;
discarded leading gates at intersections cost doubleCost. -/
theorem pair_bound (N : ℕ) (τ : ℝ) :
    ∃ A C : ℝ, 0≤A ∧ 0≤C ∧ ∀ {m : ℕ} {x : Fin N→Plane} {y : Fin N→ℝ}
      {ε ρ T : ℝ} {z : ℝ→State m}, IsFlow x y ε τ T z → 0≤T → 0≤ρ →
      ∀ j k : Fin m, ReLUBulk.neuron (z 0) k=reflect (ReLUBulk.neuron (z 0) j) →
      (∀ i, UnitInput (x i)) → (∀ t∈Icc 0 T, Tube ρ (z 0) (z t)) →
      |ε| *A*residualArea (fun t => residual x y ε (z t)) T ≤ 1/2 →
      ∀ g : Fin N→Fin m→ℝ, (∀ i l, Admissible (pre (z T) l (x i)) (g i l)) → ∀ u v : Fin N,
      let p := ReLUBulk.neuron (z 0) j
      let g₀ := fun i l => actualGate (pre (z 0) l (x i))
      let E := fun l => atom τ (z T) (z T) (x u) (x v) (g u) (g v) l -
          atom τ (z 0) (z 0) (x u) (x v) (g₀ u) (g₀ v) l-retained x ρ τ (z 0) u v g g₀ l
      |E j+E k| ≤ C*(1+‖p‖)^4*ε^2*(residualArea (fun t => residual x y ε (z t)) T)^2+
        2*(1+|τ|)*(2*ρ+ρ^2)*singleCost x ρ p+2*|τ| *doubleCost x ρ p := by
  obtain ⟨A,C,hA,hC,bulk⟩ := ReLUBulk.off_face_grid N τ
  refine ⟨A,C,hA,hC,?_⟩
  intro m x y ε ρ T z F ht hp j k mir hx tube small g ad u v p g₀ E
  let S := marked x ρ p
  have ms := stable_initial x ρ (z 0) j k mir
  obtain ⟨_,len,_⟩ := ReLUBulk.mirror_chart x mir
  let b := C*(1+‖p‖)^4*ε^2*(residualArea (fun t => residual x y ε (z t)) T)^2
  let k₁ := 2*(1+|τ|)*(2*ρ+ρ^2)
  let k₂ := 2*|τ|
  have bn : 0≤b := by dsimp [b];positivity
  have k₁n : 0≤k₁ := by dsimp [k₁];positivity
  have k₂n : 0≤k₂ := by dsimp [k₂];positivity
  change |E j+E k|≤b+k₁*singleCost x ρ p+k₂*doubleCost x ρ p
  have nz := mul_nonneg k₂n (positiveDouble x ρ p)
  by_cases empty : S=∅
  · have outside (i) : ρ*length (z 0) j < |pre (z 0) j (x i)| := by
      apply lt_of_not_ge;intro h
      have h' : i∈S := (mem_marked x ρ (z 0) j i).mpr h
      simp [empty] at h'
    have raw := bulk F ht j k hx tube outside mir small g ad u v
    dsimp only at raw
    have card : (marked x ρ (ReLUBulk.neuron (z 0) j)).card≠1 := by change S.card≠1;simp [empty]
    have zeroj : retained x ρ τ (z 0) u v g g₀ j=0 := by unfold retained;simp only [card,↓reduceIte]
    have zerok : retained x ρ τ (z 0) u v g g₀ k=0 := by unfold retained;rw [ms];simp only [card,↓reduceIte]
    dsimp only [E]
    rw [zeroj,zerok,sub_zero,sub_zero]
    have rearr (a b c d : ℝ) : a-b+(c-d)=(a+c)-(b+d) := by ring
    rw [rearr]
    exact raw.trans (by linarith [mul_nonneg k₁n (positiveSingle x ρ p)])
  have markedMass := cover_single (Finset.nonempty_iff_ne_empty.mpr empty)
  have H (l : Fin m) (hc : length (z 0) l=length (z 0) j) (hS : marked x ρ (ReLUBulk.neuron (z 0) l)=S) :
      |E l| ≤ (1+|τ|)*(2*ρ+ρ^2)*singleCost x ρ p+|τ| *doubleCost x ρ p := by
    have main := ReLUFaceContraction.gate_remainder l τ hp (hx u) (hx v)
      (tube T ⟨ht,le_rfl⟩) (g u) (g v) (g₀ u) (g₀ v) (ad u l) (ad v l)
    rw [hc,←energy_eq] at main
    let K := τ*((z 0) (l,0))^2*CircleTangentDrift.dot (x u) (x v)*(g u l*g v l-g₀ u l*g₀ v l)
    let D := atom τ (z T) (z T) (x u) (x v) (g u) (g v) l - atom τ (z 0) (z 0) (x u) (x v) (g₀ u) (g₀ v) l
    have remainder : |D-K| ≤ (1+|τ|)*(2*ρ+ρ^2)*singleCost x ρ p :=
      main.trans (mul_le_mul_of_nonneg_left markedMass (by positivity))
    change |D-(if (marked x ρ (ReLUBulk.neuron (z 0) l)).card=1 then K else 0)|≤_
    rw [hS]
    by_cases one : S.card=1
    · simp only [one,↓reduceIte]
      linarith [mul_nonneg (abs_nonneg τ) (positiveDouble x ρ p)]
    · simp only [one,↓reduceIte,sub_zero]
      have large : 1<S.card := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty);omega
      have m₂ := cover_double large
      have ag (i : Fin N) := ad i l
      have a₀ (i : Fin N) := actualGate_admissible (pre (z 0) l (x i))
      have prodg {a b : ℝ} (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) : 0≤a*b ∧ a*b≤1 :=
        ⟨mul_nonneg ha.1 hb.1,(mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul _)⟩
      have gp := prodg ⟨(ag u).1,(ag u).2.1⟩ ⟨(ag v).1,(ag v).2.1⟩
      have zp := prodg ⟨(a₀ u).1,(a₀ u).2.1⟩ ⟨(a₀ v).1,(a₀ v).2.1⟩
      have gd : |g u l*g v l-g₀ u l*g₀ v l|≤1 := abs_le.mpr ⟨by dsimp only [g₀];linarith [gp.1,zp.2],by dsimp only [g₀];linarith [gp.2,zp.1]⟩
      have a := pow_le_pow_left₀ (abs_nonneg _) (readout_bound (z 0) l) 2
      rw [sq_abs,hc,←energy_eq] at a
      have t := mul_le_mul (CircleTangentDrift.dot_bound (hx u) (hx v)) gd (abs_nonneg _) zero_le_one
      have bk : |K|≤|τ| * doubleCost x ρ p := by
        dsimp only [K]
        simp only [abs_mul,abs_of_nonneg (sq_nonneg ((z 0) (l,0))),mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul (a.trans m₂) (t.trans_eq (one_mul _)) (by positivity) (positiveDouble x ρ p)).trans_eq (mul_one _)) (abs_nonneg _)
      exact (show |D|≤|D-K|+|K| by simpa using abs_add_le (D-K) K).trans (add_le_add remainder bk)
  exact (abs_add_le _ _).trans ((add_le_add (H j rfl rfl) (H k len ms)).trans (by dsimp [k₁,k₂];linarith))

end CircleFiniteWidth.ReLUGridExpansion
