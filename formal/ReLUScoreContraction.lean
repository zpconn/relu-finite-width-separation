module
public import ReLUFaceObserved
public import ReLUGridMean
import all ReLUFaceObserved
import all ReLUGridExpansion
import all ReLUFaceOrientation
import all ReLUFacePrimitive
import all ReLUFaceContraction
import all ReLUFaceSamples
import all ReLUTargetModes
import all ReLUTubeProbability
import all ReLUTubeMeasure
import all CircleFlowPath
import all CircleTangentDrift
import all ClarkeKink
import all MirrorParity
import Mathlib.Tactic

/-! Exact conversion from singleton physical Gram atoms to the unsorted
observed endpoint score. Multiple tubes carry a second-order initial charge. -/
@[expose] public section
noncomputable section
open Classical Real MeasureTheory Filter Set MirrorParity CircleFlowPath CircleTangentDrift CircleFiniteMesh
open CircleFiniteWidth.ReLUExperiment CircleFiniteWidth.ReLUFaceSamples CircleFiniteWidth.ReLUFaceOrientation
open CircleFiniteWidth.ReLUBulkExpectation CircleFiniteWidth.ReLUGridExpansion CircleFiniteWidth.ReLUTubeMeasure
open CircleFiniteWidth.ReLUTargetModes CircleFiniteWidth.ReLUFaceObserved
namespace CircleFiniteWidth.ReLUScoreContraction

/-- A constant-row contraction with the first 1/N in the physical grid
operator. The remaining row 1/N and the width factor enter in the total. -/
def contract {N : ℕ} (a : Fin N→Fin N→ℝ) (r : Fin N→ℝ) :=
  (∑ u, ∑ v, a u v*r v)/N

theorem contract_add {N : ℕ} (a b : Fin N→Fin N→ℝ) (r : Fin N→ℝ) :
    contract (fun u v => a u v+b u v) r=contract a r+contract b r := by
  simp only [contract,add_mul,Finset.sum_add_distrib,add_div]

theorem contract_mul {N : ℕ} (c : ℝ) (a : Fin N→Fin N→ℝ) (r : Fin N→ℝ) :
    contract (fun u v => c*a u v) r=c*contract a r := by
  simp only [contract,mul_assoc,←Finset.mul_sum,mul_div_assoc]

private def orientation {N L : ℕ} (z : Sample L) (j : Fin L) (i : Fin N) :=
  decide (0<(mark (angle N i) z j).1.2)

private theorem integrand_as {N L : ℕ} (hn : 3≤N) (ho : Odd N) (β : ℝ) (q : Bool) (i : Fin N)
    (g : ℝ→Fin N→Fin (L+L)→ℝ) (z : Sample L) (j : Fin L) (t : ℝ) :
    let r := raw N (SmoothBias.rate q) β t
    let d := orientation z j i
    let h := actualGate (pre (initial z) (particle j false) (circleInput N i))
    let a := g t i (particle j false)
    let b := g t i (particle j true)
    integrand i β q g z j t=CircleKink.projectedFace (ReLUFacePrimitive.ambient (circleInput N) i (tangentGate i d) r)
      (-r i/N) (a+b-2*h) (a^2+b^2-2*h^2) := by
  intro r d h a b
  have e := (physical_sides hn ho (SmoothBias.rate q) β t i d).1
  have s : -r i/N=self N β q i t := by unfold r raw self CircleKappaLargeGrid.selfVelocity;ring
  change _=CircleKink.projectedFace _ _ _ _
  rw [e,s]
  dsimp only [h]
  rw [initial_gate]
  rfl

private theorem bounded_integrand {N L : ℕ} (hn : 3≤N) (ho : Odd N) (β : ℝ) (q : Bool) (i : Fin N)
    (g : ℝ→Fin N→Fin (L+L)→ℝ) (z : Sample L) (j : Fin L) (t : ℝ) (v : State (L+L)) (ad : gridGates v (g t)) :
    |integrand i β q g z j t| ≤ 5*‖raw N (SmoothBias.rate q) β t‖ := by
  rw [integrand_as hn ho]
  let r := raw N (SmoothBias.rate q) β t
  let x := circleInput N
  let d := orientation z j i
  let h := tangentGate i d
  let a := g t i (particle j false)
  let b := g t i (particle j true)
  let e := actualGate (pre (initial z) (particle j false) (x i))
  let u := ReLUFacePrimitive.ambient x i h r
  let s := -r i/N
  have hself : h i=0 := by simp [h,tangentGate,actualGate]
  have hd (l : Fin N) : |CircleStrataDynamics.dot (x l) (x i)|≤1 := by rw [node_dot];exact abs_cos_le_one _
  have sr := ReLUFacePrimitive.split_drive x i h h r (by rw [node_dot];simp) (fun _ _ => rfl)
  rw [hself,mul_zero,add_zero] at sr
  have hu : |u|≤‖r‖ := by
    dsimp only [u];rw [←sr]
    exact ReLUFacePrimitive.drive_bound x i h r hd (fun l => by
      have z := actualGate_admissible (sign d*sin (angle N l-angle N i));exact (abs_of_nonneg z.1).trans_le z.2.1)
  have posN : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  have hs : |s|≤‖r‖ := by
    dsimp only [s];rw [abs_div,abs_neg,show |(N:ℝ)|=(N:ℝ) from abs_of_nonneg (Nat.cast_nonneg N)]
    exact (div_le_self (abs_nonneg _) posN).trans (norm_le_pi_norm r i)
  have ga := ad i (particle j false)
  have gb := ad i (particle j true)
  have ge := actualGate_admissible (pre (initial z) (particle j false) (x i))
  have ba : 0≤a ∧ a≤1 := ⟨ga.1,ga.2.1⟩
  have bb : 0≤b ∧ b≤1 := ⟨gb.1,gb.2.1⟩
  have be : 0≤e ∧ e≤1 := ⟨ge.1,ge.2.1⟩
  have d₁ : |a+b-2*e|≤2 := abs_le.mpr ⟨by linarith [ba.1,bb.1,be.2],by linarith [ba.2,bb.2,be.1]⟩
  have d₂ : |a^2+b^2-2*e^2|≤2 := by
    have pow {v : ℝ} (h : 0≤v ∧ v≤1) : v^2≤1 := (pow_le_pow_left₀ h.1 h.2 2).trans_eq (one_pow 2)
    exact abs_le.mpr ⟨by linarith [sq_nonneg a,sq_nonneg b,pow be],by linarith [pow ba,pow bb,sq_nonneg e]⟩
  change |(s/2-u)*(a+b-2*e)-s*(a^2+b^2-2*e^2)|≤5*‖r‖
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have v := abs_sub (s/2) u
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at v
  have p := mul_le_mul v d₁ (abs_nonneg _) (by positivity)
  have q := mul_le_mul hs d₂ (abs_nonneg _) (norm_nonneg _)
  linarith

private theorem mirrorMarked {N L : ℕ} (ρ : ℝ) (z : Sample L) (j : Fin L) (d : Bool) :
    marked (circleInput N) ρ (ReLUBulk.neuron (initial z) (particle j d))=marked (circleInput N) ρ (z j) := by
  rw [particle_initial]
  cases d <;> simp [marked,ReLUTubeProbability.tube,ReLUTubeProbability.energy] <;> rfl

/-- The unmasked projected gates vanish on all nodes outside the current
particle's initial tubes, including at gate-sticking times. -/
theorem integrand_off {N L : ℕ} (i : Fin N) (β : ℝ) (q : Bool) (g : ℝ→Fin N→Fin (L+L)→ℝ)
    (z : Sample L) (j : Fin L) (t ρ : ℝ) (v : State (L+L)) (ad : gridGates v (g t))
    (tube : Tube ρ (initial z) v) (off : i∉marked (circleInput N) ρ (z j)) :
    integrand i β q g z j t=0 := by
  have pred (b : Bool) : i∉marked (circleInput N) ρ (ReLUBulk.neuron (initial z) (particle j b)) := by
    rw [mirrorMarked];exact off
  have gate (b : Bool) : g t i (particle j b)=CircleKappaGate.initGate (mark (angle N i) z j).2 := by
    have o := not_le.mp ((mem_marked _ ρ _ _ _).not.mp (pred b))
    exact (ReLUFacePrimitive.off_gate (grid_unit i) tube o (ad i _)).trans (initial_gate i z j b)
  simp only [integrand,gate,CircleKink.projectedFace];ring

private theorem mirrorSquared {L : ℕ} (z : Sample L) (j : Fin L) (d : Bool) :
    (initial z (particle j d,0))^2=(z j).1^2 := by
  have h := congrArg Prod.fst (particle_initial z j d)
  change initial z (particle j d,0) = if d then -(z j).1 else (z j).1 at h
  rw [h];cases d <;> simp

private theorem singleton {N L : ℕ} (hn : 3≤N) (ho : Odd N) (β : ℝ) (q : Bool)
    (g : ℝ→Fin N→Fin (L+L)→ℝ) (z : Sample L) (j : Fin L) (t ρ : ℝ)
    (v : State (L+L)) (ad : gridGates v (g t)) (tube : Tube ρ (initial z) v)
    (i : Fin N) (one : marked (circleInput N) ρ (z j)={i}) :
    let τ := SmoothBias.rate q
    let s := initial z
    let ret := fun b u l => retained (circleInput N) ρ τ s u l (g t) (startGates s) (particle j b)
    contract (ret false) (raw N τ β t)+contract (ret true) (raw N τ β t)=
      τ*(z j).1^2*integrand i β q g z j t := by
  intro τ s ret
  let x := circleInput N
  let r := raw N τ β t
  let h := fun l : Fin N => startGates s l (particle j false)
  let g' := fun b l => g t l (particle j b)
  let G := fun b u l => (g' b u*g' b l-h u*h l)*CircleStrataDynamics.dot (x u) (x l)
  have eqh (b : Bool) (l : Fin N) : startGates s l (particle j b)=h l :=
    (initial_gate l z j b).trans (initial_gate l z j false).symm
  have m (b : Bool) : marked x ρ (ReLUBulk.neuron s (particle j b))={i} := (mirrorMarked ρ z j b).trans one
  have seed (b : Bool) : ρ*length s (particle j b) ≥ |pre s (particle j b) (x i)| := by
    apply (mem_marked _ ρ _ _ _).mp;rw [m];exact Finset.mem_singleton_self _
  have off (b : Bool) (l : Fin N) (ne : l≠i) : ρ*length s (particle j b) < |pre s (particle j b) (x l)| := by
    apply lt_of_not_ge;intro o
    have e := (mem_marked x ρ s (particle j b) l).mpr o
    rw [m,Finset.mem_singleton] at e;exact ne e
  have stable (b : Bool) (l : Fin N) (ne : l≠i) : g' b l=h l :=
    (ReLUFacePrimitive.off_gate (grid_unit l) tube (off b l ne) (ad l _)).trans (eqh b l)
  have mask (l) (ne : l≠i) : h l=tangentGate i (orientation z j i) l := by
    have hh := actual_orientation s (particle j false) i _ (seed false) (off false) l ne
    rw [(mark_geometry i z j false rfl).2.1] at hh
    exact hh
  have half : (∑ l∈Finset.univ.erase i, h l*CircleStrataDynamics.dot (x l) (x i))= -(1/2:ℝ) := by
    rw [←half_cosine hn ho i (orientation z j i)]
    exact Finset.sum_congr rfl (fun l hl => by rw [mask l (Finset.ne_of_mem_erase hl)])
  have amb : ReLUFacePrimitive.ambient x i h r=ReLUFacePrimitive.ambient x i (tangentGate i (orientation z j i)) r := by
    unfold ReLUFacePrimitive.ambient
    rw [show (∑ l∈Finset.univ.erase i,r l*(h l*CircleStrataDynamics.dot (x l) (x i)))=
      ∑ l∈Finset.univ.erase i, r l*(tangentGate i (orientation z j i) l*CircleStrataDynamics.dot (x l) (x i)) from
      Finset.sum_congr rfl (fun l hl => by rw [mask l (Finset.ne_of_mem_erase hl)])]
  have a := ReLUFaceContraction.paired_face x i (g' false) (g' true) h r (stable false) (stable true)
    (by rw [node_dot];simp) half
  change contract (G false) r+contract (G true) r=_ at a
  have eq (b : Bool) (u l : Fin N) : ret b u l=(τ*(z j).1^2)*G b u l := by
    dsimp only [ret,retained]
    rw [m,Finset.card_singleton]
    simp only [↓reduceIte]
    dsimp only [s]
    rw [mirrorSquared]
    rw [show startGates (initial z) u (particle j b)=h u from eqh b u,show startGates (initial z) l (particle j b)=h l from eqh b l]
    dsimp only [G,g']
    change _=τ*(z j).1^2*((g t u (particle j b)*g t l (particle j b)-h u*h l)*CircleTangentDrift.dot (x u) (x l))
    ring
  have eqc (b : Bool) : contract (ret b) r=(τ*(z j).1^2)*contract (G b) r := by
    rw [show ret b = fun u l => (τ*(z j).1^2)*G b u l from funext (fun u => funext (eq b u)),contract_mul]
  change contract (ret false) r+contract (ret true) r=_
  rw [eqc,eqc,←mul_add,a,amb,integrand_as hn ho]
  rfl

/-- Per physical independent pair, contraction agrees exactly with the sum
of all unmasked observed scores outside actual multiple-face intersections. -/
theorem pair_score {N L : ℕ} (hn : 3≤N) (ho : Odd N) (β : ℝ) (q : Bool)
    (g : ℝ→Fin N→Fin (L+L)→ℝ) (z : Sample L) (j : Fin L) (t ρ : ℝ)
    (v : State (L+L)) (ad : gridGates v (g t)) (tube : Tube ρ (initial z) v) :
    let τ := SmoothBias.rate q
    let r := raw N τ β t
    let s := initial z
    let ret := fun b u l => retained (circleInput N) ρ τ s u l (g t) (startGates s) (particle j b)
    |(contract (ret false) r+contract (ret true) r)-
      τ*(z j).1^2*(∑ i : Fin N, integrand i β q g z j t)| ≤
      (5*(N:ℝ)*|τ| *‖r‖)*doubleCost (circleInput N) ρ (z j) := by
  intro τ r s ret
  let M := marked (circleInput N) ρ (z j)
  have nn := mul_nonneg (show 0≤5*(N:ℝ)*|τ| *‖r‖ by positivity) (positiveDouble (circleInput N) ρ (z j))
  by_cases one : M.card=1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp one
    have eq := singleton hn ho β q g z j t ρ v ad tube i hi
    dsimp only at eq
    rw [show (∑ l,integrand l β q g z j t)=integrand i β q g z j t by
      apply Finset.sum_eq_single i
      · intro l _ hl;apply integrand_off _ _ _ _ _ _ _ _ _ ad tube;change l∉M;rw [hi];simpa using hl
      · simp]
    change |(contract (ret false) r+contract (ret true) r)-_|≤_
    rw [show contract (ret false) r+contract (ret true) r=_ from eq,sub_self,abs_zero];exact nn
  have no (b) : contract (ret b) r=0 := by
    unfold contract
    have eq (u l) : ret b u l=0 := by
      dsimp only [ret,retained];rw [mirrorMarked];simp only [show (marked (circleInput N) ρ (z j)).card≠1 from one,↓reduceIte]
    simp [eq]
  rw [no,no,zero_add,zero_sub,abs_neg]
  by_cases empty : M=∅
  · have zero (i) : integrand i β q g z j t=0 := by apply integrand_off _ _ _ _ _ _ _ _ _ ad tube;change i∉M;rw [empty];simp
    simp only [zero,Finset.sum_const_zero,mul_zero,abs_zero];exact nn
  have many : 1<M.card := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty);omega
  have a : (z j).1^2≤doubleCost (circleInput N) ρ (z j) := ((le_add_of_nonneg_right
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) : (z j).1^2≤ReLUTubeProbability.energy (z j)).trans (cover_double many)
  have ss := (Finset.abs_sum_le_sum_abs (fun i : Fin N => integrand i β q g z j t) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bounded_integrand hn ho β q i g z j t v ad))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ss
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤(z j).1^2 from sq_nonneg _)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left a (abs_nonneg τ)) ss (abs_nonneg _)
    (mul_nonneg (abs_nonneg τ) (positiveDouble _ _ _))).trans_eq (by ring)

end CircleFiniteWidth.ReLUScoreContraction
