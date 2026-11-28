module
public import ThroughSelection
public import CircleFlowPath
public import KappaRepeller
import all ThroughSelection
import all ClarkeKink
import Mathlib.Tactic

/-! Stability of time-dependent one-face dynamics with errors in the actual
normal velocity. The gate may be any value on the vertical segment at zero. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory CircleKink
open scoped Topology
namespace CircleReLUFaceStability

/-- A physical branch on one time interval, with an additive velocity defect.
No pointwise convergence of gates (and no measurable choice of a witness) is needed. -/
structure Window (l r X : ℝ → ℝ) (a b E : ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval X a b
  ode : ∀ᵐ t ∂volume.restrict (Ioc a b), ∃ g v : ℝ, GateAt (X t) g ∧
    HasDerivAt X v t ∧ |v-normalVelocity (l t) (r t) g| ≤ E

theorem of_characteristic {l r X G : ℝ → ℝ} (s : CircleThroughSelection.Characteristic l r X G)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Window l r X a b 0 := by
  refine ⟨s.ac _ _ ha hab,?_⟩
  filter_upwards [s.ode _ _ ha hab] with t h
  exact ⟨_,_,h.1,h.2,by simp⟩

theorem perturb_fields {l r L R X : ℝ → ℝ} {a b E : ℝ} (w : Window L R X a b 0)
    (err : ∀ᵐ t ∂volume.restrict (Ioc a b), |L t-l t| ≤ E ∧ |R t-r t| ≤ E) :
    Window l r X a b E := by
  refine ⟨w.ac,?_⟩
  filter_upwards [w.ode,err] with t h e
  obtain ⟨g,v,hg,hv,he⟩ := h
  have eq := abs_nonpos_iff.mp he
  refine ⟨g,v,hg,hv,?_⟩
  rw [sub_eq_zero.mp eq]
  have h : normalVelocity (L t) (R t) g-normalVelocity (l t) (r t) g=
      (1-g)*(L t-l t)+g*(R t-r t) := by unfold normalVelocity; ring
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hg.2.1),abs_of_nonneg hg.1]
  nlinarith only [mul_le_mul_of_nonneg_left e.1 (sub_nonneg.mpr hg.2.1),mul_le_mul_of_nonneg_left e.2 hg.1]

private theorem pos_ac {X : ℝ → ℝ} {a b : ℝ} (w : AbsolutelyContinuousOnInterval X a b) :
    AbsolutelyContinuousOnInterval (fun t => max (X t) 0) a b :=
  (LipschitzWith.id.max_const 0).comp_absolutelyContinuousOnInterval w

private theorem pos_diff {X : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (w : AbsolutelyContinuousOnInterval X a b) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), DifferentiableAt ℝ (fun u => max (X u) 0) t := by
  filter_upwards [ae_restrict_of_ae (pos_ac w).ae_differentiableAt,
    ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t h ht
  exact h (by rw [uIcc_of_le hab]; exact ⟨ht.1.le,ht.2⟩)

private theorem relu_deriv {X : ℝ → ℝ} {t v g : ℝ} (d : HasDerivAt X v t)
    (p : DifferentiableAt ℝ (fun u => max (X u) 0) t) (h : GateAt (X t) g) :
    HasDerivAt (fun u => max (X u) 0) (g*v) t :=
  CircleFlowPath.relu_derivative d p ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩

/-- A uniform residual in both velocities controls the error without any
control on gate differences. The sole expansion term is the increasing jump. -/
private theorem one_side {l r X Y : ℝ → ℝ} {a b E F : ℝ} (hab : a ≤ b) (e : 0 ≤ E) (f : 0 ≤ F)
    (x : Window l r X a b E) (y : Window l r Y a b F)
    (ji : IntervalIntegrable (fun t => max (r t-l t) 0) volume a b) :
    max (X b-Y b) 0  ≤  max (X a-Y a) 0+(E+F)*(b-a)+∫ t in a..b,max (r t-l t) 0 := by
  let D := fun t => X t-Y t
  have ac := pos_ac (x.ac.fun_sub y.ac)
  have integ := integral_mono_ae (μ:=volume.restrict (Ioc a b))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp ac.intervalIntegrable_deriv)
    ((integrableOn_const (C:=E+F) (hs:=measure_Ioc_lt_top.ne)).add ji.1) (by
      filter_upwards [x.ode,y.ode,pos_diff hab (x.ac.fun_sub y.ac)] with t hx hy pd
      obtain ⟨g,v,hg,hv,vg⟩ := hx
      obtain ⟨h,w,hh,hw,wh⟩ := hy
      by_cases pos : 0<D t
      · have gate : GateAt (D t) 1 := ⟨by norm_num,le_rfl,fun h => (not_lt_of_gt pos h).elim,fun _ => rfl⟩
        have d := relu_deriv (X:=D) (hv.sub hw) pd gate
        change deriv (fun u => max (D u) 0) t  ≤  _
        rw [d.deriv,one_mul]
        have gh := gate_order hh hg (sub_pos.mp pos)
        have jump : normalVelocity (l t) (r t) g-normalVelocity (l t) (r t) h  ≤  max (r t-l t) 0 := by
          rw [show normalVelocity (l t) (r t) g-normalVelocity (l t) (r t) h=(g-h)*(r t-l t) by unfold normalVelocity; ring]
          calc _  ≤  (g-h)*max (r t-l t) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr gh)
               _  ≤  1*max (r t-l t) 0 := mul_le_mul_of_nonneg_right (by linarith [hg.2.1,hh.1]) (le_max_right _ _)
               _ = _ := one_mul _
        change _  ≤  E+F+_
        linarith [(abs_le.mp vg).2,(abs_le.mp wh).1]
      · have gate : GateAt (D t) 0 := ⟨le_rfl,by norm_num,fun _ => rfl,fun h => (pos h).elim⟩
        change deriv (fun u => max (D u) 0) t  ≤  _
        rw [(relu_deriv (X:=D) (hv.sub hw) pd gate).deriv,zero_mul]
        change 0 ≤ E+F+max _ _
        linarith [le_max_right (r t-l t) 0])
  rw [←intervalIntegral.integral_of_le hab] at integ
  rw [ac.integral_deriv_eq_sub] at integ
  simp only [Pi.add_apply] at integ
  rw [←intervalIntegral.integral_of_le hab,intervalIntegral.integral_add intervalIntegrable_const ji,
    intervalIntegral.integral_const,smul_eq_mul] at integ
  linarith

theorem jump_stability {l r X Y : ℝ → ℝ} {a b E F : ℝ} (hab : a ≤ b) (e : 0 ≤ E) (f : 0 ≤ F)
    (x : Window l r X a b E) (y : Window l r Y a b F)
    (ji : IntervalIntegrable (fun t => max (r t-l t) 0) volume a b) :
    |X b-Y b|  ≤  |X a-Y a|+(E+F)*(b-a)+∫ t in a..b,max (r t-l t) 0 := by
  have hx := one_side hab e f x y ji
  have hy := one_side hab f e y x ji
  have p : max (X a-Y a) 0  ≤  |X a-Y a| := max_le (le_abs_self _) (abs_nonneg _)
  have q : max (Y a-X a) 0  ≤  |X a-Y a| := by rw [abs_sub_comm]; exact max_le (le_abs_self _) (abs_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith [le_max_left (X b-Y b) 0,le_max_left (Y b-X b) 0]

def chart (A B u : ℝ) := A*u+(B-A)*max u 0

private theorem chart_nonpos {A B u : ℝ} (h : u ≤ 0) : chart A B u=A*u := by
  simp [chart,max_eq_right h]

private theorem chart_nonneg {A B u : ℝ} (h : 0 ≤ u) : chart A B u=B*u := by
  simp only [chart,max_eq_left h]; ring

private theorem chart_dist {A B : ℝ} (ha : 0<A) (hb : 0<B) (u v : ℝ) :
    min A B*|u-v|  ≤  |chart A B u-chart A B v| ∧
      |chart A B u-chart A B v|  ≤  max A B*|u-v| := by
  have pa := le_min ha.le hb.le
  have pm : min A B ≤ A := min_le_left _ _
  have qm : min A B ≤ B := min_le_right _ _
  have px : A ≤ max A B := le_max_left _ _
  have qx : B ≤ max A B := le_max_right _ _
  have ordered (x y : ℝ) (hxy : x ≤ y) :
      min A B*(y-x) ≤ chart A B y-chart A B x ∧ chart A B y-chart A B x ≤ max A B*(y-x) := by
    by_cases hn : y ≤ 0
    · rw [chart_nonpos hn,chart_nonpos (hxy.trans hn),←mul_sub]
      exact ⟨mul_le_mul_of_nonneg_right pm (sub_nonneg.mpr hxy),mul_le_mul_of_nonneg_right px (sub_nonneg.mpr hxy)⟩
    by_cases hp : 0 ≤ x
    · rw [chart_nonneg (hp.trans hxy),chart_nonneg hp,←mul_sub]
      exact ⟨mul_le_mul_of_nonneg_right qm (sub_nonneg.mpr hxy),mul_le_mul_of_nonneg_right qx (sub_nonneg.mpr hxy)⟩
    have np := (lt_of_not_ge hp).le
    have pp := (lt_of_not_ge hn).le
    rw [chart_nonneg pp,chart_nonpos np]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_right qm pp,mul_le_mul_of_nonneg_right qx pp,
      mul_le_mul_of_nonpos_right pm np,mul_le_mul_of_nonpos_right px np]
  rcases le_total v u with h|h
  · have e := ordered v u h
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg ((mul_nonneg pa (sub_nonneg.mpr h)).trans e.1)]
    exact e
  · have e := ordered u v h
    rw [abs_sub_comm u v,abs_sub_comm (chart _ _ u),abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg ((mul_nonneg pa (sub_nonneg.mpr h)).trans e.1)]
    exact e

/-- Under a piecewise-linear coordinate change, an arbitrary contact gate
is represented by a reweighted convex combination of the side velocities.
A trajectory with zero normal position and nonzero normal derivative forms
a null set, so the chain rule also covers all sticking times. -/
theorem Window.chart {l r X : ℝ → ℝ} {A B a b E : ℝ} (w : Window l r X a b E)
    (hab : a ≤ b) (ha : 0<A) (hb : 0<B) :
    Window (fun t => A*l t) (fun t => B*r t) (fun t => chart A B (X t)) a b (max A B*E) := by
  refine ⟨(w.ac.const_mul A).fun_add ((pos_ac w.ac).const_mul (B-A)),?_⟩
  filter_upwards [w.ode,pos_diff hab w.ac] with t ht pd
  obtain ⟨g,v,hg,hv,he⟩ := ht
  let d := B*(1-g)+A*g
  have h0 := hg.1
  have h1 := hg.2.1
  have dpos : 0<d := by
    by_cases h : g=0
    · simp [d,h,hb]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hb.le (sub_nonneg.mpr h1))
        (mul_pos ha (lt_of_le_of_ne h0 (Ne.symm h)))
  let H := A*g/d
  let s := A*B/d
  have H0 : 0 ≤ H := div_nonneg (mul_nonneg ha.le h0) dpos.le
  have H1 : H ≤ 1 := (div_le_iff₀ dpos).mpr (by dsimp only [d]; nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h1)])
  have Hz : g=0 → H=0 := by intro eq; simp [H,eq]
  have Ho : g=1 → H=1 := by intro eq; simp [H,d,eq,ha.ne']
  have sx : s=(1-H)*A+H*B := by dsimp [s,H]; field_simp; dsimp [d]; ring
  have s0 : 0 ≤ s := div_nonneg (mul_nonneg ha.le hb.le) dpos.le
  have sli : s ≤ max A B := by
    rw [sx]
    nlinarith only [mul_le_mul_of_nonneg_left (le_max_left A B) (sub_nonneg.mpr H1),
      mul_le_mul_of_nonneg_left (le_max_right A B) H0]
  have val : s*normalVelocity (l t) (r t) g=normalVelocity (A*l t) (B*r t) H := by
    unfold normalVelocity
    dsimp [s,H]
    field_simp
    dsimp [d]
    ring
  have gate : GateAt (CircleReLUFaceStability.chart A B (X t)) H := by
    refine ⟨H0,H1,fun hh => Hz (hg.2.2.1 ?_),fun hh => Ho (hg.2.2.2 ?_)⟩
    · by_contra! p; rw [chart_nonneg p] at hh; exact (not_lt_of_ge (mul_nonneg hb.le p)) hh
    · by_contra! p; rw [chart_nonpos p] at hh; exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le p)) hh
  have kd := (hv.const_mul A).add ((relu_deriv hv pd hg).const_mul (B-A))
  have ge : A*v+(B-A)*(g*v)=s*v := by
    rcases lt_trichotomy (X t) 0 with h|h|h
    · simp [s,d,hg.2.2.1 h,hb.ne']
    · have g0 : GateAt (X t) 0 := by simp [GateAt,h]
      have g1 : GateAt (X t) 1 := by simp [GateAt,h]
      have je := (relu_deriv hv pd g0).unique (relu_deriv hv pd g1)
      have vz : v=0 := by simpa only [zero_mul,one_mul,eq_comm] using je
      simp [vz]
    · rw [hg.2.2.2 h]; simp [s,d,hg.2.2.2 h,ha.ne']; ring
  refine ⟨H,s*v,gate,kd.congr_deriv ge,?_⟩
  rw [←val,←mul_sub,abs_mul,abs_of_nonneg s0]
  exact mul_le_mul sli he (abs_nonneg _) (ha.le.trans (le_max_left _ _))

theorem transformed_stability {l r X Y : ℝ → ℝ} {a b A B E F : ℝ} (hab : a ≤ b)
    (ha : 0<A) (hb : 0<B) (he : 0 ≤ E) (hf : 0 ≤ F)
    (x : Window l r X a b E) (y : Window l r Y a b F)
    (ji : IntervalIntegrable (fun t => max (B*r t-A*l t) 0) volume a b) :
    min A B*|X b-Y b|  ≤  max A B*(|X a-Y a|+(E+F)*(b-a))+
      ∫ t in a..b,max (B*r t-A*l t) 0 := by
  have hM := ha.le.trans (le_max_left A B)
  have h := jump_stability hab (mul_nonneg hM he) (mul_nonneg hM hf) (x.chart hab ha hb) (y.chart hab ha hb) ji
  apply (chart_dist ha hb _ _).1.trans (h.trans ?_)
  have p := (chart_dist ha hb (X a) (Y a)).2
  linarith only [add_le_add_right p ((max A B*E+max A B*F)*(b-a)+∫ t in a..b,max (B*r t-A*l t) 0),
    show max A B*(|X a-Y a|+(E+F)*(b-a))=max A B*|X a-Y a|+(max A B*E+max A B*F)*(b-a) by ring]

def penalty (l r : ℝ → ℝ) (k : ℕ) (t : ℝ) := max (r t-((k:ℝ)+1)*l t) 0

theorem penalty_zero {l r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hl : Continuous l)
    (hr : Continuous r) (hp : ∀ᵐ t ∂volume.restrict (Ioc a b), 0<l t) :
    Tendsto (fun k : ℕ => ∫ t in a..b, penalty l r k t) atTop (𝓝 0) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  let μ := volume.restrict (Ioc a b)
  have limit := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=penalty l r)
    (f:=fun _ => (0:ℝ)) (fun t => |r t|)
    (fun k => (show Continuous (penalty l r k) by unfold penalty; fun_prop).aestronglyMeasurable)
    (hr.abs.intervalIntegrable (μ:=volume) a b).1
    (fun k => hp.mono (fun t ht => by
      have h : 0 ≤ ((k:ℝ)+1)*l t := by positivity
      change ‖max (r t-((k:ℝ)+1)*l t) 0‖ ≤ |r t|
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self (r t)]) (abs_nonneg _)))
    (hp.mono (fun t ht => by
      obtain ⟨n,hn⟩ := exists_nat_ge (r t/l t)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with k hk
      have h := (div_le_iff₀ ht).mp (hn.trans (Nat.cast_le.mpr hk))
      exact (max_eq_right (by nlinarith : r t-((k:ℝ)+1)*l t ≤ 0)).symm))
  simpa only [integral_zero] using limit

/-- On a rightward crossing window, the limiting incoming speed may tend
to zero at the ends of the window. Positivity almost everywhere suffices,
even if the outgoing speed changes sign. -/
theorem through_convergence {l r Y : ℝ → ℝ} {X : ℕ → ℝ → ℝ} {E : ℕ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hl : Continuous l) (hr : Continuous r)
    (incoming : ∀ᵐ t ∂volume.restrict (Ioc a b), 0<l t)
    (x : ∀ n,Window l r (X n) a b (E n)) (y : Window l r Y a b 0)
    (nn : ∀ n,0 ≤ E n) (he : Tendsto E atTop (𝓝 0))
    (hi : Tendsto (fun n => X n a) atTop (𝓝 (Y a))) :
    Tendsto (fun n => X n b) atTop (𝓝 (Y b)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨k,hk⟩ := ((penalty_zero hab hl hr incoming).eventually_lt_const (by linarith : (0:ℝ)<η/2)).exists
  let A := (k:ℝ)+1
  have hA : 1 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hpos := zero_lt_one.trans_le hA
  have init : Tendsto (fun n => A*(|X n a-Y a|+E n*(b-a))) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,zero_mul,add_zero,mul_zero] using
      (((hi.sub_const (Y a)).abs.add (he.mul_const (b-a))).const_mul A)
  filter_upwards [init.eventually_lt_const (by linarith : (0:ℝ)<η/2)] with n hn
  rw [Real.dist_eq]
  have bound := transformed_stability (A:=A) (B:=1) hab hpos zero_lt_one (nn n) le_rfl
    (x n) y ((show Continuous (fun t => max (1*r t-A*l t) 0) by fun_prop).intervalIntegrable a b)
  simp only [min_eq_right hA,max_eq_left hA,one_mul,add_zero] at bound
  change (∫ t in a..b,max (r t-A*l t) 0)<η/2 at hk
  linarith

theorem Window.reflect {l r X : ℝ → ℝ} {a b E : ℝ} (x : Window l r X a b E) :
    Window (fun t => -r t) (fun t => -l t) (fun t => -X t) a b E := by
  refine ⟨x.ac.neg,?_⟩
  filter_upwards [x.ode] with t h
  obtain ⟨g,v,hg,hv,he⟩ := h
  refine ⟨1-g,-v,CircleThroughSelection.reflected_gate hg,hv.neg,?_⟩
  rw [show -v-normalVelocity (-r t) (-l t) (1-g)= -(v-normalVelocity (l t) (r t) g) by unfold normalVelocity;ring,abs_neg]
  exact he

theorem leftward_convergence {l r Y : ℝ → ℝ} {X : ℕ → ℝ → ℝ} {E : ℕ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hl : Continuous l) (hr : Continuous r)
    (incoming : ∀ᵐ t ∂volume.restrict (Ioc a b), r t<0)
    (x : ∀ n,Window l r (X n) a b (E n)) (y : Window l r Y a b 0)
    (nn : ∀ n,0 ≤ E n) (he : Tendsto E atTop (𝓝 0)) (hi : Tendsto (fun n => X n a) atTop (𝓝 (Y a))) :
    Tendsto (fun n => X n b) atTop (𝓝 (Y b)) := by
  have h := through_convergence hab hr.neg hl.neg (incoming.mono fun t ht => neg_pos.mpr ht)
    (fun n => (x n).reflect) y.reflect nn he hi.neg
  simpa only [neg_neg] using h.neg

theorem through_unique {l r X Y : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hl : Continuous l) (hr : Continuous r)
    (incoming : (∀ᵐ t ∂volume.restrict (Ioc a b), 0<l t) ∨ (∀ᵐ t ∂volume.restrict (Ioc a b), r t<0))
    (x : Window l r X a b 0) (y : Window l r Y a b 0) (hi : X a=Y a) : X b=Y b := by
  have init : Tendsto (fun _ : ℕ => X a) atTop (𝓝 (Y a)) := hi ▸ tendsto_const_nhds
  rcases incoming with h|h
  · exact tendsto_nhds_unique tendsto_const_nhds (through_convergence hab hl hr h (fun _ => x) y (fun _ => le_rfl) tendsto_const_nhds init)
  · exact tendsto_nhds_unique tendsto_const_nhds (leftward_convergence hab hl hr h (fun _ => x) y (fun _ => le_rfl) tendsto_const_nhds init)

end CircleReLUFaceStability
