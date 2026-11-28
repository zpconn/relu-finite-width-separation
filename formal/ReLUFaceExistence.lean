module
public import KappaPathTrace
public import CircleInclusionExistence
import all CirclePathSelection
import all CircleInclusionExistence
import all ClarkeKink
import all KappaPathTrace
import all KappaLargeGrid
import all KappaPositive
import Mathlib.Tactic

/-! Borel one-dimensional Filippov characteristics for bounded continuous side
speeds. Time is the first component of an autonomous two-dimensional inclusion. -/
public section
noncomputable section
open MeasureTheory Set Filter Metric CircleKink CircleThroughSelection CircleInclusionExistence CirclePathSelection
open scoped Topology NNReal
namespace CircleFiniteWidth.ReLUFaceExistence

private abbrev State := ℝ × ℝ
private def cell (d : Bool) : Set State := if d then {z | 0≤z.2} else {z | z.2≤0}
private def velocity (l r : ℝ → ℝ) (d : Bool) (z : State) : State :=
  (1,if d then r z.1 else l z.1)
private abbrev field (l r : ℝ → ℝ) := incidentHull cell (velocity l r)

private theorem branches (l r : ℝ → ℝ) (z : State) (x : State) (hx : x∈field l r z) :
    ∃ g, GateAt z.2 g ∧ x=(1,normalVelocity (l z.1) (r z.1) g) := by
  have image_neg (h : z.2<0) : (fun i => velocity l r i z) '' {i | z∈cell i} = {(1,l z.1)} := by
    ext w
    constructor
    · rintro ⟨i,hi,rfl⟩
      cases i <;> simp [cell,velocity,h.not_ge] at *
    · intro hw
      exact ⟨false,h.le,hw.symm⟩
  have image_pos (h : 0<z.2) : (fun i => velocity l r i z) '' {i | z∈cell i} = {(1,r z.1)} := by
    ext w
    constructor
    · rintro ⟨i,hi,rfl⟩
      cases i <;> simp [cell,velocity,h.not_ge] at *
    · intro hw
      exact ⟨true,h.le,hw.symm⟩
  rcases lt_trichotomy z.2 0 with hn|hz|hp
  · have ex : x=(1,l z.1) := by simpa only [incidentHull,image_neg hn,convexHull_singleton,mem_singleton_iff] using hx
    exact ⟨0,gate_neg hn,by simp [ex,normalVelocity]⟩
  · have im : (fun i => velocity l r i z) '' {i | z∈cell i} = {(1,l z.1),(1,r z.1)} := by
      ext w
      constructor
      · rintro ⟨i,_,rfl⟩; cases i <;> simp [velocity]
      · rintro (h|h)
        · exact ⟨false,hz.le,h.symm⟩
        · exact ⟨true,hz.ge,h.symm⟩
    rw [field,incidentHull,im,convexHull_pair,segment_eq_image] at hx
    obtain ⟨g,hg,rfl⟩ := hx
    refine ⟨g,by rw [hz];exact gate_zero hg,?_⟩
    ext <;> simp [normalVelocity]
  · have ex : x=(1,r z.1) := by simpa only [incidentHull,image_pos hp,convexHull_singleton,mem_singleton_iff] using hx
    exact ⟨1,gate_pos hp,by simp [ex,normalVelocity]⟩

private theorem selected {l r : ℝ → ℝ} (hl : Continuous l) (hr : Continuous r) (K : ℝ≥0)
    (hK : 1 ≤ (K:ℝ)) (lb : ∀ t, |l t|≤K) (rb : ∀ t, |r t|≤K) :
    ∃ f : State → C(ℝ≥0,State), Measurable f ∧ ∀ x, f x 0=x ∧ LipschitzWith K (f x) ∧
      ∀ T : ℝ, ∀ᵐ t : ℝ, t∈Icc 0 T → ∃ v∈field l r (realPath (f x) t), HasDerivAt (realPath (f x)) v t := by
  let F := field l r
  have hc (i : Bool) : IsClosed (cell i) := by cases i <;> simp only [cell,ite_false,ite_true,Bool.false_eq_true] <;> first | exact isClosed_le continuous_const continuous_snd | exact isClosed_le continuous_snd continuous_const
  have hv (i : Bool) : Continuous (velocity l r i) := by cases i <;> unfold velocity <;> simp only [ite_false,ite_true,Bool.false_eq_true] <;> fun_prop
  have uh := upperHemicontinuous_incidentHull cell (velocity l r) hc hv
  have non (z : State) : (F z).Nonempty := by
    obtain h|h := le_total z.2 0
    · exact ⟨_,subset_convexHull ℝ _ ⟨false,h,rfl⟩⟩
    · exact ⟨_,subset_convexHull ℝ _ ⟨true,h,rfl⟩⟩
  have co (z : State) : Convex ℝ (F z) := convex_convexHull ℝ _
  have cl (z : State) : IsClosed (F z) := ((toFinite {i | z∈cell i}).image (fun i => velocity l r i z)).isCompact_convexHull ℝ |>.isClosed
  have bound (z : State) (v : State) (h : v∈F z) : ‖v‖≤K := by
    obtain ⟨g,hg,rfl⟩ := branches l r z v h
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_one,Real.norm_eq_abs]
    refine ⟨hK,?_⟩
    unfold normalVelocity
    have a := abs_add_le ((1-g)*l z.1) (g*r z.1)
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hg.2.1),abs_of_nonneg hg.1] at a
    exact a.trans (by nlinarith [mul_le_mul_of_nonneg_left (lb z.1) (sub_nonneg.mpr hg.2.1),mul_le_mul_of_nonneg_left (rb z.1) hg.1])
  let S := {p : C(ℝ≥0,State) | LipschitzWith K p} ∩ ⋂ n, testedPrefix F n
  have closed : IsClosed S := ((isClosed_setOfPred_lipschitzWith K).preimage
    (continuous_pi fun t => (continuous_eval_const t : Continuous (fun p : C(ℝ≥0,State) => p t)))).inter
    (isClosed_iInter (fun n => isClosed_prefix uh n))
  have ex (x : State) : ∃ p∈S, p 0=x := by
    obtain ⟨p,ini,lip,hp⟩ := exists_solution_bounded_field F uh non co cl K bound x
    exact ⟨p,⟨lip,mem_iInter.mpr (fun n => supportPath_of_inclusion (realPath_lipschitz lip).lipschitzOnWith.absolutelyContinuousOnInterval (hp n))⟩,ini⟩
  obtain ⟨f,me,sol⟩ := exists_measurable_global_trajectory 0 S closed ex (fun _ _ => ⟨K,fun _ hp _ => hp.1.lipschitzOnWith⟩)
  refine ⟨f,me,fun z => ⟨(sol z).2,(sol z).1.1,fun T => ?_⟩⟩
  obtain ⟨n,hn⟩ := exists_nat_ge T
  exact inclusion_of_lipschitz_supportPath uh co cl (realPath_lipschitz (sol z).1.1).lipschitzOnWith
    (supportPath_mono (mem_iInter.mp (sol z).1.2 n) hn)

private def selectedGate (x v l r : ℝ) :=
  if x<0 then 0 else if 0<x then 1 else min 1 (max 0 ((v-l)/(r-l)))

private theorem selected_gate_graph (x v l r : ℝ) : GateAt x (selectedGate x v l r) := by
  rcases lt_trichotomy x 0 with h|h|h
  · simpa [selectedGate,h] using gate_neg h
  · subst x
    simp only [selectedGate,lt_irrefl,ite_false]
    exact gate_zero ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  · simpa [selectedGate,h,h.not_gt] using gate_pos h

private theorem selected_gate_velocity {x v l r g : ℝ} (hg : GateAt x g)
    (hv : v=normalVelocity l r g) : normalVelocity l r (selectedGate x v l r)=v := by
  by_cases hl : x<0
  · rw [selectedGate,ite_eq_left hl,hv,hg.2.2.1 hl]
  by_cases hr : 0<x
  · rw [selectedGate,ite_eq_right hl,ite_eq_left hr,hv,hg.2.2.2 hr]
  by_cases h : r=l
  · simp [normalVelocity,h] at hv ⊢; linarith only [hv]
  have e : (v-l)/(r-l)=g := by rw [div_eq_iff (sub_ne_zero.mpr h),hv,normalVelocity];ring
  rw [selectedGate,ite_eq_right hl,ite_eq_right hr,e,max_eq_right hg.1,min_eq_right hg.2.1,hv]

/-- A jointly Borel path and pointwise physical gate solving the given bounded
continuous scalar inclusion for every initial label. The derivative selects a gate
on stationary portions without requiring any uniqueness of the original inclusion. -/
theorem exists_characteristics (l r : ℝ → ℝ) (hl : Continuous l) (hr : Continuous r)
    (K : ℝ≥0) (hK : 1≤(K:ℝ)) (lb : ∀ t≥0, |l t|≤K) (rb : ∀ t≥0, |r t|≤K) :
    ∃ X G : ℝ → ℝ → ℝ, Measurable X.uncurry ∧ Measurable G.uncurry ∧
      (∀ z, LipschitzWith K (X z)) ∧ (∀ z, X z 0=z) ∧ (∀ t≥0, ∀ z, GateAt (X z t) (G t z)) ∧
      ∀ z, Characteristic l r (X z) (fun t => G t z) := by
  let L := fun t => l (max t 0)
  let R := fun t => r (max t 0)
  obtain ⟨f,mf,path⟩ := selected (l:=L) (r:=R) (hl.comp (continuous_id.max continuous_const))
    (hr.comp (continuous_id.max continuous_const)) K hK (fun t => lb _ (le_max_right _ _))
    (fun t => rb _ (le_max_right _ _))
  let Z (z : ℝ) := realPath (f (0,z))
  let X (z t : ℝ) := (Z z t).2
  let G (t z : ℝ) := selectedGate (X z t) (deriv (X z) t) (l t) (r t)
  have path0 (z : ℝ) : Z z 0=(0,z) := by simpa [Z,realPath] using (path (0,z)).1
  have lip (z : ℝ) : LipschitzWith K (Z z) := realPath_lipschitz (path (0,z)).2.1
  have pv (z T : ℝ) := (path (0,z)).2.2 T
  have clock (z t : ℝ) (ht : 0≤t) : (Z z t).1=t := by
    have ac := (LipschitzWith.prod_fst.comp (lip z)).lipschitzOnWith.absolutelyContinuousOnInterval (a:=0) (b:=t)
    have deriv1 : ∀ᵐ s ∂volume.restrict (Ioc 0 t), deriv (fun u => (Z z u).1) s=1 := by
      filter_upwards [ae_restrict_of_ae (μ:=volume) (pv z t),ae_restrict_mem measurableSet_Ioc] with s hs ht'
      obtain ⟨v,hv,dv⟩ := hs ⟨ht'.1.le,ht'.2⟩
      obtain ⟨g,_,e⟩ := branches L R (Z z s) v hv
      have fd : HasDerivAt (fun u => (Z z u).1) v.1 s := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s dv
      simpa only [e] using fd.deriv
    have q := ac.integral_deriv_eq_sub
    change (∫ u in (0:ℝ)..t, deriv (fun u => (Z z u).1) u) = (Z z t).1-(Z z 0).1 at q
    rw [intervalIntegral.integral_of_le ht,integral_congr_ae deriv1,←intervalIntegral.integral_of_le ht,intervalIntegral.integral_const,path0] at q
    simpa using q.symm
  let E := fun (p : C(ℝ≥0,State)) (t : ℝ) => (realPath p t).2
  have ce : Continuous E.uncurry := continuous_snd.comp (continuous_eval.comp
    (continuous_fst.prodMk (Real.lipschitzWith_toNNReal.continuous.comp continuous_snd)))
  have mm : Measurable (fun p : ℝ × ℝ => (f (0,p.1),p.2)) :=
    (mf.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  have mx : Measurable X.uncurry := ce.measurable.comp mm
  have md : Measurable (fun p : ℝ × ℝ => deriv (X p.1) p.2) :=
    (measurable_deriv_with_param ce).comp mm
  have mg : Measurable G.uncurry := by
    unfold G selectedGate Function.uncurry
    apply Measurable.ite (measurableSet_lt (mx.comp measurable_swap) measurable_const) measurable_const
    apply Measurable.ite (measurableSet_lt measurable_const (mx.comp measurable_swap)) measurable_const
    exact measurable_const.min (measurable_const.max (((md.comp measurable_swap).sub (hl.measurable.comp measurable_fst)).div
      ((hr.measurable.comp measurable_fst).sub (hl.measurable.comp measurable_fst))))
  refine ⟨X,G,mx,mg,fun z => by simpa only [X,Function.comp_def,one_mul] using LipschitzWith.prod_snd.comp (lip z),fun z => congrArg Prod.snd (path0 z),fun _ _ _ => selected_gate_graph ..,?_⟩
  intro z
  refine ⟨fun _ _ _ _ => (LipschitzWith.prod_snd.comp (lip z)).lipschitzOnWith.absolutelyContinuousOnInterval,?_⟩
  intro a b ha hab
  filter_upwards [ae_restrict_of_ae (μ:=volume) (pv z b),ae_restrict_mem measurableSet_Ioc] with t ht hu
  have h0 := ha.trans hu.1.le
  obtain ⟨v,hv,dv⟩ := ht ⟨h0,hu.2⟩
  obtain ⟨g,hg,e⟩ := branches L R (Z z t) v hv
  have hd : HasDerivAt (X z) v.2 t := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dv
  have vel : deriv (X z) t=normalVelocity (l t) (r t) g := by rw [hd.deriv,e]; simp [L,R,clock z t h0,max_eq_left h0]
  exact ⟨selected_gate_graph ..,hd.congr_deriv ((selected_gate_velocity hg vel).trans hd.deriv).symm⟩

open CircleKappa CircleKappaLargeGrid

/-- The actual two-branch face family is nonempty for every positive spectral pair.
Joint position measurability is retained for choices made at a later switching time. -/
theorem exists_lipschitz_family {N a b : ℝ} (hn : 0<N) (ha : 0≤a) (hb : 0≤b) (c C : ℝ) :
    ∃ (f : PathFamily N a b c C) (K : ℝ≥0), Measurable f.xp.uncurry ∧ Measurable f.xm.uncurry ∧
      (∀ z, LipschitzWith K (f.xp z)) ∧ (∀ z, LipschitzWith K (f.xm z)) := by
  let B := 1+|C|+(1+|c|)/(2*N)
  have e (d : ℝ) (hd : 0≤d) (t : ℝ) (ht : 0≤t) : |decay d t|≤1 := by
    rw [abs_of_pos (show 0<decay d t from Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) ht)
  have K1 : 1≤B := by
    dsimp [B]; linarith [abs_nonneg C, show 0≤(1+|c|)/(2*N) by positivity]
  let K : ℝ≥0 := ⟨B,zero_le_one.trans K1⟩
  have bounds (t : ℝ) (ht : 0≤t) : |leftV N a b c C t|≤K ∧ |rightV N a b c C t|≤K := by
    have co : |C*decay b t| ≤ |C| := by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (e b hb t ht)
    have sc : |selfVelocity N a b c t/2| ≤ (1+|c|)/(2*N) := by
      rw [selfVelocity,div_div,abs_div,abs_of_pos (mul_pos hn (by norm_num)),mul_comm N 2]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (abs_add_le _ _).trans
      rw [abs_mul];exact add_le_add (e a ha t ht) (mul_le_of_le_one_right (abs_nonneg _) (e b hb t ht))
    exact ⟨(abs_sub _ _).trans ((add_le_add co sc).trans (by change _≤1+|C|+(1+|c|)/(2*N); linarith)),
      (abs_add_le _ _).trans ((add_le_add co sc).trans (by change _≤1+|C|+(1+|c|)/(2*N); linarith))⟩
  let l := leftV N a b c C
  let r := rightV N a b c C
  have hl : Continuous l := by unfold l leftV selfVelocity decay;fun_prop
  have hr : Continuous r := by unfold r rightV selfVelocity decay;fun_prop
  obtain ⟨X,G,mx,mg,lx,ini,gate,ode⟩ := exists_characteristics l r hl hr K K1
    (fun t ht => (bounds t ht).1) (fun t ht => (bounds t ht).2)
  obtain ⟨Y,H,my,mh,ly,ini',gate',ode'⟩ := exists_characteristics (fun t => -l t) (fun t => -r t) hl.neg hr.neg K K1
    (fun t ht => (abs_neg _).trans_le (bounds t ht).1) (fun t ht => (abs_neg _).trans_le (bounds t ht).2)
  exact ⟨⟨X,Y,G,H,ini,ini',mg,mh,gate,gate',ode,ode'⟩,K,mx,my,lx,ly⟩

theorem exists_family {N a b : ℝ} (hn : 0<N) (ha : 0≤a) (hb : 0≤b) (c C : ℝ) :
    ∃ f : PathFamily N a b c C, Measurable f.xp.uncurry ∧ Measurable f.xm.uncurry := by
  obtain ⟨f,_,p,m,_,_⟩ := exists_lipschitz_family hn ha hb c C
  exact ⟨f,p,m⟩

end CircleFiniteWidth.ReLUFaceExistence
