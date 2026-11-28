module
public import ReLUPreReleaseFaces
public import ReLUPhysicalMarks
public import ReLUFaceExistence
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


private theorem r_bound (i : Fin 3) {t : ℝ} (ht : 0≤t) : |r i t| ≤ 2 := by
  have a0 : 0≤a := by have := N3RateData.slow_bounds.1;unfold a;linarith
  have b0 : 0≤b := by have := N3RateData.slow_bounds.2.2.1;unfold b;linarith
  have ea : exp (-a*t)≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a0) ht)
  have eb : exp (-b*t)≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b0) ht)
  have cd : |(circleGrid 3 i).1| ≤ 1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
  unfold r ReLUResonance.modes
  have h := abs_sub_le (-exp (-a*t)) 0 (exp (-b*t)*(circleGrid 3 i).1)
  simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (exp_pos _)] at h
  linarith [mul_le_mul eb cd (abs_nonneg _) zero_le_one]

private theorem signs (d : Bool) : |sg d|=1 := by cases d <;> norm_num [sg]

/-- Existence of a Borel pre-release population family with a common
time Lipschitz bound. Its normal label uses the actual slow layer rate. -/
theorem exists_population : ∃ X : Family, Solves X ∧
    (∀ i d, Measurable (Function.uncurry (X i d))) ∧
    ∀ i d p, LipschitzWith 1 (X i d p) := by
  classical
  have ex (i k : Fin 3) (d : Bool) := ReLUFaceExistence.exists_characteristics (left k d) (right i k d)
    (by unfold left r ReLUResonance.modes;fun_prop) (by unfold right r ReLUResonance.modes;fun_prop)
    1 le_rfl (by
      intro t ht;rw [left,abs_mul,signs,one_mul,abs_div];norm_num
      linarith [r_bound k ht]) (by
      intro t ht;rw [right,abs_mul,signs,one_mul]
      have H := abs_sub_le (r k t/6) 0 (r i t/3)
      norm_num [abs_div] at H
      norm_num;linarith [r_bound k ht,r_bound i ht])
  choose Y G mY _ lip start _ path using ex
  let X : Family := fun i d p t => Y i (offNode i p) d (label p) t
  refine ⟨X,⟨fun i d p => start i _ d _,fun i d p t ht =>
    of_characteristic (path i _ d _) le_rfl ht.1⟩,?_,fun i d p => lip i _ d _⟩
  intro i d
  have ml : Measurable label := by unfold label;fun_prop
  have m (k : Fin 3) : Measurable (fun x : Marks × ℝ => Y i k d (label x.1) x.2) :=
    (mY i k d).comp ((ml.comp measurable_fst).prodMk measurable_snd)
  have ms : MeasurableSet {x : Marks × ℝ | 0<x.1.1.2} := measurableSet_lt measurable_const (by fun_prop)
  convert (m (neighbor i true)).ite ms (m (neighbor i false)) using 1
  · ext x
    by_cases hz : 0<x.1.1.2 <;> simp [X,Function.uncurry,offNode,hz]
  · infer_instance


theorem dot_nodes (i j : Fin 3) :
    MirrorParity.dot (circleGrid 3 i) (circleGrid 3 j) = if i=j then 1 else -(1:ℝ)/2 := by
  simp only [node_eq]
  fin_cases i <;> fin_cases j <;> norm_num [node,MirrorParity.dot] <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3)]

def singleGate (i k : Fin 3) (g : ℝ) (j : Fin 3) := if j=i then g else if j=k then 1 else 0

/-- Unscaled two-row projection of a single neuron's normalized hidden Gram. -/
def rowAction (g u : Fin 3 → ℝ) (j : Fin 3) := (∑ l,
  g j*g l*MirrorParity.dot (circleGrid 3 j) (circleGrid 3 l)*u l)/3

theorem single_row_difference (i k : Fin 3) (ik : i≠k) (h g : ℝ) (u : Fin 3 → ℝ) :
    let F := fun x => rowAction (singleGate i k x) u 1-rowAction (singleGate i k x) u 2
    F g-F h=rowChange i k (u i) (u k) h g := by
  intro F
  fin_cases i <;> fin_cases k <;> simp_all [F,rowAction,singleGate,Fin.sum_univ_three,dot_nodes,rowChange,v] <;> ring

/-- Measurability of the unique integrated primitive in the microscopic
marks follows from the Borel selector on paths and the explicit time weight. -/
theorem response_measurable (X : Family) (hm : ∀ i d, Measurable (Function.uncurry (X i d)))
    (i : Fin 3) (d : Bool) : Measurable (response X i d) := by
  classical
  have tpos : 0 ≤ T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le
  have mWeighted (F : Marks → ℝ → ℝ) (mF : Measurable (Function.uncurry F)) :
      Measurable (fun p => weighted (F p)) := by
    have hc : ContDiff ℝ 1 W := by unfold W; fun_prop
    have m (t : ℝ) : Measurable (fun p => F p t) := mF.comp (measurable_id.prodMk measurable_const)
    have mi : Measurable (fun p => ∫ t in (0:ℝ)..T,deriv W t*F p t) := by
      rw [show (fun p => ∫ t in (0:ℝ)..T,deriv W t*F p t) = fun p =>
          ∫ t in Ioc 0 T, deriv W t*F p t by simp only [intervalIntegral.integral_of_le tpos]]
      exact ((hc.continuous_deriv_one.measurable.comp measurable_snd).mul mF).stronglyMeasurable.integral_prod_right'.measurable
    exact (((m T).const_mul _).sub ((m 0).const_mul _)).sub mi
  have mi : Measurable initGate := Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const measurable_const
  have mp := mWeighted (X i d) (hm i d)
  have mm := mWeighted (fun p t => max (X i d p t) 0) ((hm i d).max measurable_const)
  have kmeas (k : Fin 3) : Measurable (fun p => branch i k d (initGate p) (X i d p)) := by
    have bb : Measurable (fun p => ∫ t in 0..T,W t*base i k d (initGate p) t) := by
      simp only [intervalIntegral.integral_of_le tpos]
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 T))
        (f:=fun x : Marks × ℝ => W x.2*base i k d (initGate x.1) x.2)
      apply Measurable.stronglyMeasurable
      change Measurable (fun x : Marks × ℝ => W x.2*(sg d*(r k x.2/6-initGate x.1*r i x.2/3)))
      have ms (j : Fin 3) : Continuous (r j) := by unfold r ReLUResonance.modes;fun_prop
      have mw : Continuous W := by unfold W;fun_prop
      fun_prop
    exact (((mm.sub (mi.mul bb)).const_mul _).add ((mp.sub bb).const_mul _))
  have mpos : MeasurableSet {p : Marks | 0<p.1.2} := measurableSet_lt measurable_const (by fun_prop)
  convert (kmeas (neighbor i true)).ite mpos (kmeas (neighbor i false)) using 1
  · ext p; by_cases hz : 0<p.1.2 <;> simp [response,offNode,hz]
  · infer_instance

end CircleFiniteWidth.ReLUPreReleaseFaces
