module
public import ReLUPreReleaseFaces
public import ReLUPhysicalMarks
import all ReLUFaceWeights
import all CircleEscape
import all MirrorParity
import Mathlib.Tactic

/-! The reflected three-node projected response integrated against the limiting
Gaussian tangent/readout marks and Lebesgue normal coordinate. -/
@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set MirrorParity
open scoped Topology NNReal
namespace CircleFiniteWidth.ReLUPreReleaseFaces
open ReLUTubeMeasure CircleReLUFaceStability

def neighbor (i : Fin 3) (positive : Bool) : Fin 3 := i+(if positive then 1 else 2)

theorem neighbor_other (i : Fin 3) (d : Bool) : i≠neighbor i d := by
  fin_cases i <;> cases d <;> decide

theorem neighbor_swap (i : Fin 3) (d : Bool) : neighbor (swap i) (!d)=swap (neighbor i d) := by
  fin_cases i <;> cases d <;> decide

private def node (i : Fin 3) : Plane :=
  ![(1,0), (-(1:ℝ)/2,sqrt 3/2), (-(1:ℝ)/2,-sqrt 3/2)] i

private theorem node_eq (i : Fin 3) : circleGrid 3 i = node i := by
  have e₁ : 2*π/3 = π-π/3 := by ring
  have e₂ : (2*π/3)*2 = π+π/3 := by ring
  fin_cases i <;> norm_num [circleGrid,CircleEscape.gridPoint,node,e₁,e₂,
    Real.cos_sub,Real.sin_sub,Real.cos_add,Real.sin_add,Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring_nf
  rw [show π*(4/3)=π+π/3 by ring,Real.cos_add,Real.sin_add]
  norm_num [Real.cos_pi_div_three,Real.sin_pi_div_three]
  ring

def tangent (i : Fin 3) (s : ℝ) : Plane :=
  (-s*(circleGrid 3 i).2,s*(circleGrid 3 i).1)

/-- Cyclic neighbors are the two possible off-face gates at a tangent mark. -/
theorem tangent_orientation (i j : Fin 3) (s : ℝ) (hs : s≠0) :
    0 < dot (tangent i s) (circleGrid 3 j) ↔
      j=neighbor i (decide (0<s)) := by
  simp only [tangent,node_eq]
  rcases lt_or_gt_of_ne hs with h|h
  · have hh : ¬0<s := not_lt.mpr h.le
    simp only [hh,decide_false]
    fin_cases i <;> fin_cases j <;> norm_num [dot,node,neighbor]
      <;> nlinarith [mul_pos_of_neg_of_neg h (neg_lt_zero.mpr (sqrt_pos.mpr (by norm_num : (0:ℝ)<3))),
        sq_sqrt (by norm_num : (0:ℝ)≤3)]
  · simp only [h,decide_true]
    fin_cases i <;> fin_cases j <;> norm_num [dot,node,neighbor]
      <;> nlinarith [mul_pos h (sqrt_pos.mpr (by norm_num : (0:ℝ)<3)),sq_sqrt (by norm_num : (0:ℝ)≤3)]

def offNode (i : Fin 3) (p : Marks) := neighbor i (decide (0<p.1.2))
def label (p : Marks) := p.2/((1/2)*|p.1.1|)
def initGate (p : Marks) : ℝ := if 0<p.2 then 1 else 0
def reflectMark : Marks ≃ᵐ Marks where
  toFun p := ((p.1.1,-p.1.2),p.2)
  invFun p := ((p.1.1,-p.1.2),p.2)
  left_inv := by intro p;simp
  right_inv := by intro p;simp
  measurable_toFun := by change Measurable (fun p : Marks => ((p.1.1,-p.1.2),p.2)); fun_prop
  measurable_invFun := by change Measurable (fun p : Marks => ((p.1.1,-p.1.2),p.2)); fun_prop

theorem reflect_law : MeasurePreserving reflectMark limitingMarks limitingMarks := by
  have hn : MeasurePreserving (Neg.neg : ℝ → ℝ) normal normal := ⟨by fun_prop,by
    simpa only [neg_zero] using (gaussianReal_map_neg (μ:=(0:ℝ)) (v:=(1:ℝ≥0)))⟩
  exact ((MeasurePreserving.id normal).prod hn).prod (MeasurePreserving.id volume)

theorem off_reflect (i : Fin 3) (p : Marks) (hp : p.1.2 ≠ 0) :
    offNode (swap i) (reflectMark p)=swap (offNode i p) := by
  apply Eq.trans _ (neighbor_swap i (decide (0<p.1.2)))
  change neighbor _ (decide (0 < -p.1.2))=neighbor _ _
  rcases lt_or_gt_of_ne hp with h|h <;> simp [h,h.not_gt]

private theorem regular_marks : ∀ᵐ p ∂limitingMarks, p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 ∧ p.2 ≠ 0 := by
  have h0 : ∀ᵐ x ∂normal, x≠0 := by
    let _ := nullSingletonClass_gaussianReal (μ:=0) (by norm_num : (1:ℝ≥0)≠0)
    exact normal.ae_ne _
  have ha : ∀ᵐ p ∂markLaw, p.1≠0 := measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually h0
  have hb : ∀ᵐ p ∂markLaw, p.2≠0 := measurePreserving_snd.quasiMeasurePreserving.tendsto_ae.eventually h0
  have h₁ : ∀ᵐ p ∂limitingMarks, p.1.1≠0 ∧ p.1.2≠0 := (Measure.quasiMeasurePreserving_fst (μ:=markLaw) (ν:=volume)).tendsto_ae.eventually (ha.and hb)
  have h₂ : ∀ᵐ p ∂limitingMarks, p.2≠0 := (Measure.quasiMeasurePreserving_snd (μ:=markLaw) (ν:=volume)).tendsto_ae.eventually (volume.ae_ne (0:ℝ))
  filter_upwards [h₁,h₂] with p h g using ⟨h.1,h.2,g⟩

abbrev Family := Fin 3 → Bool → Marks → ℝ → ℝ

/-- The intermediate law may choose any admissible paths on the mark of
each oriented face. Pre-release uniqueness makes the final statement
independent of all of those choices. -/
structure Solves (X : Family) : Prop where
  starts : ∀ i d p, X i d p 0=label p
  equation : ∀ i d p, ∀ t ∈ Icc 0 T,
    Window (left (offNode i p) d) (right i (offNode i p) d) (X i d p) 0 t 0

def response (X : Family) (i : Fin 3) (d : Bool) (p : Marks) :=
  branch i (offNode i p) d (initGate p) (X i d p)

theorem population_cancellation (X : Family) (H : Solves X) (d : Bool)
    (weight : Marks → ℝ) (even : ∀ p, weight (reflectMark p)=weight p) :
    (∑ i : Fin 3, ∫ p, weight p*response X i d p ∂limitingMarks)=0 := by
  let J (i : Fin 3) := ∫ p, weight p*response X i d p ∂limitingMarks
  have anti (i : Fin 3) : J (swap i) = -J i := by
    rw [show J (swap i)=∫ p, weight (reflectMark p)*response X (swap i) d (reflectMark p)
      ∂limitingMarks from (reflect_law.integral_comp' (fun p => weight p*response X (swap i) d p)).symm]
    change _ = -(∫ p, weight p*response X i d p ∂limitingMarks)
    rw [←integral_neg]
    apply integral_congr_ae
    filter_upwards [regular_marks] with p hp
    have k := off_reflect i p hp.2.1
    have lab : label (reflectMark p)=label p := rfl
    have gate : initGate (reflectMark p)=initGate p := rfl
    have yz := H.equation (swap i) d (reflectMark p)
    simp only [k] at yz
    have hid := branch_reflection i (offNode i p) (neighbor_other _ _) d (initGate p)
      (ζ:=label p) (div_ne_zero hp.2.2 (mul_ne_zero (by norm_num) (abs_ne_zero.mpr hp.1)))
      (H.starts i d p) ((H.starts (swap i) d (reflectMark p)).trans lab) (H.equation i d p) yz
    simp only [response,k,gate,even,hid,mul_neg]
  have sum := Equiv.sum_comp swap J
  have hz : (∑ i, J i) = -(∑ i,J i) := by
    calc _ = ∑ i,J (swap i) := sum.symm
         _ = _ := by simp only [anti,Finset.sum_neg_distrib]
  change ∑ i,J i=0
  linarith

end CircleFiniteWidth.ReLUPreReleaseFaces
