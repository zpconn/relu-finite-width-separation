module
public import ReLUMixedCoefficient
public import ReLUFaceExistence
public import ReLUResonance
import all ReLUMixedCoefficient
import all KappaPathTrace
import all KappaLargeGrid
import all KappaPositive
import all ClarkeKink
import all KappaGateEnvelope
import Mathlib.Tactic

/-! The symmetric three-node face admits immediate release after its unique common zero.
Either exit direction has the same physical projected flux. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory CircleKink CircleKappa CircleKappaLargeGrid CircleKappaGate CircleThroughSelection
open scoped Topology NNReal
namespace CircleFiniteWidth.ReLUImmediate
open ReLUMixedCoefficient ReLUResonance

def Immediate {a b : ℝ} (f : PathFamily 3 a b (-1/2) 0) :=
  ∀ t, zeroTime a b<t → ∀ z, f.xm z t≠0

def w (a b t : ℝ) := -selfVelocity 3 a b (-1/2) t/2

private theorem w_eq (a b t : ℝ) : w a b t = R a b t/6 := by unfold w selfVelocity R decay;ring

theorem sign_before {a b t : ℝ} (h : b<a) (ht : t≤zeroTime a b) : w a b t≤0 := by
  rw [w_eq,residual_factor]
  have e : exp (-(a-b)*zeroTime a b)≤exp (-(a-b)*t) := exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by linarith))
  rw [root_exp h] at e
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr e)) (by norm_num)

theorem sign_after {a b t : ℝ} (h : b<a) (ht : zeroTime a b<t) : 0<w a b t := by
  rw [w_eq,residual_factor]
  have e : exp (-(a-b)*t)<exp (-(a-b)*zeroTime a b) := exp_lt_exp.mpr (mul_lt_mul_of_neg_left ht (by linarith))
  rw [root_exp h] at e
  exact div_pos (mul_pos (exp_pos _) (sub_pos.mpr e)) (by norm_num)

private theorem sides (a b : ℝ) :
    leftV 3 a b (-1/2) 0 = w a b ∧ rightV 3 a b (-1/2) 0 =fun t => -w a b t := by
  constructor <;> funext t <;> simp only [leftV,rightV,w,zero_mul,zero_sub,zero_add] <;> ring

/-- At the release a particle at zero is sent to the positive side. Particles
already strictly on the negative side retain that sign. The Borel gate and the
absolutely continuous path solve the original equation for every label. -/
theorem exists_immediate {a b : ℝ} (hb : 0<b) (h : b<a) :
    ∃ f : PathFamily 3 a b (-1/2) 0, Immediate f ∧ Measurable f.xp.uncurry ∧ Measurable f.xm.uncurry := by
  obtain ⟨f,K,mx,my,_,lip⟩ := ReLUFaceExistence.exists_lipschitz_family (by norm_num : (0:ℝ)<3)
    (hb.trans h).le hb.le (-1/2) 0
  let s := zeroTime a b
  have hs : 0<s := time_pos h
  let W := fun t => max (w a b t) 0
  let J := fun t : ℝ => ∫ u in (0:ℝ)..t, W u
  have cW : Continuous W := by unfold W w selfVelocity decay;fun_prop
  have dJ (t : ℝ) : HasDerivAt J (W t) t := intervalIntegral.integral_hasDerivAt_right
    (cW.intervalIntegrable _ _) cW.aestronglyMeasurable.stronglyMeasurableAtFilter cW.continuousAt
  have cJ : Continuous J := continuous_iff_continuousAt.mpr (fun t => (dJ t).continuousAt)
  have j0 {t : ℝ} (ht : 0≤t) (hts : t≤ s) : J t=0 := by
    rw [show J t=∫ u in Ioc 0 t,W u from intervalIntegral.integral_of_le ht]
    apply integral_eq_zero_of_ae
    exact (ae_restrict_mem measurableSet_Ioc).mono (fun u hu => max_eq_right (sign_before h (hu.2.trans hts)))
  have jp {t : ℝ} (ht : s<t) : 0<J t :=
    intervalIntegral.integral_pos (hs.trans ht) cW.continuousOn (fun u _ => le_max_right _ _)
      ⟨t,⟨(hs.trans ht).le,le_rfl⟩,(sign_after h ht).trans_le (le_max_left _ _)⟩
  let dir := fun z => if f.xm z s<0 then (-1:ℝ) else 1
  let X := fun z t => f.xm z (min t s)+dir z*J t
  let G := fun t z => if t≤ s then f.gm t z else if f.xm z s<0 then (0:ℝ) else 1
  have ms : Measurable (fun z => f.xm z s) := my.comp (measurable_id.prodMk measurable_const)
  have md : Measurable dir := Measurable.ite (measurableSet_lt ms measurable_const) measurable_const measurable_const
  have mX : Measurable X.uncurry := (my.comp (measurable_fst.prodMk (measurable_snd.min measurable_const))).add
    ((md.comp measurable_fst).mul (cJ.measurable.comp measurable_snd))
  have mG : Measurable G.uncurry := Measurable.ite (measurableSet_le measurable_fst measurable_const) f.gm_meas
    (Measurable.ite (measurableSet_lt (ms.comp measurable_snd) measurable_const) measurable_const measurable_const)
  have pre (z t : ℝ) (ht : 0≤t) (hts : t≤ s) : X z t=f.xm z t := by simp [X,min_eq_left hts,j0 ht hts]
  have post (z t : ℝ) (ht : s<t) : X z t=f.xm z s+dir z*J t := by simp [X,min_eq_right ht.le]
  have pg (t : ℝ) (ht : s<t) (z : ℝ) : GateAt (X z t) (G t z) ∧ X z t≠0 := by
    rw [post z t ht]; dsimp only [G,dir]; rw [ite_eq_right ht.not_ge]
    by_cases hz : f.xm z s<0
    · simp only [ite_eq_left hz,neg_one_mul]
      have q := sub_neg.mpr (hz.trans (jp ht))
      exact ⟨gate_neg q,q.ne⟩
    · simp only [ite_eq_right hz,one_mul]
      have q := add_pos_of_nonneg_of_pos (le_of_not_gt hz) (jp ht)
      exact ⟨gate_pos q,q.ne'⟩
  have ac (z u v : ℝ) (hu : 0≤u) (huv : u≤v) : AbsolutelyContinuousOnInterval (X z) u v := by
    have j := (cW.intervalIntegrable (μ:=volume) 0 v).absolutelyContinuousOnInterval_intervalIntegral
      (left_mem_uIcc (a:=0) (b:=v))
    have p := ((lip z).comp ((LipschitzWith.id (α:=ℝ)).min_const s)).lipschitzOnWith.absolutelyContinuousOnInterval (a:=0) (b:=v)
    apply (p.fun_add (j.const_mul (dir z))).mono
    rw [uIcc_of_le huv,uIcc_of_le (hu.trans huv)]
    exact Icc_subset_Icc hu le_rfl
  have ode (z : ℝ) : Characteristic (fun t => -leftV 3 a b (-1/2) 0 t) (fun t => -rightV 3 a b (-1/2) 0 t)
      (X z) (fun t => G t z) := by
    refine ⟨ac z,?_⟩
    intro u v hu huv
    filter_upwards [(f.neg z).ode u v hu huv,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (μ:=volume) (volume.ae_ne s)] with t old hm ne
    rcases lt_or_gt_of_ne ne with ht|ht
    · have t0 := hu.trans_lt hm.1
      have loc : X z =ᶠ[𝓝 t] f.xm z := mem_of_superset (isOpen_Ioo.mem_nhds (Set.mem_Ioo.mpr ⟨t0,ht⟩))
        (fun y hy => pre z y hy.1.le hy.2.le)
      simpa only [SolvesAt,pre z t t0.le ht.le,G,ite_eq_left ht.le] using And.intro old.1 (old.2.congr_of_eventuallyEq loc)
    · refine ⟨(pg t ht z).1,?_⟩
      have loc : X z =ᶠ[𝓝 t] (fun y => f.xm z s+dir z*J y) :=
        mem_of_superset (isOpen_Ioi.mem_nhds ht) (fun y hy => post z y hy)
      have d := (((dJ t).const_mul (dir z)).const_add (f.xm z s)).congr_of_eventuallyEq loc
      apply d.congr_deriv
      simp only [(sides a b).1,(sides a b).2,neg_neg,G,ht.not_ge,ite_false,dir,W,max_eq_left (sign_after h ht).le,normalVelocity]
      split <;> ring
  exact ⟨⟨f.xp,X,f.gp,G,f.xp0,fun z => (pre z 0 le_rfl hs.le).trans (f.xm0 z),f.gp_meas,mG,f.gp_gate,
    fun t ht z => by by_cases hts : t≤ s; simpa only [pre z t ht hts,G,ite_eq_left hts] using f.gm_gate t ht z; exact (pg t (lt_of_not_ge hts) z).1,
    f.pos,ode⟩,fun t ht z => (pg t ht z).2,mx,mX⟩

private theorem plus_unique {a b t z : ℝ} (h : b<a) (ht : 0≤t) (hz : z≠0)
    (f g : PathFamily 3 a b (-1/2) 0) : f.xp z t=g.xp z t := by
  let s := zeroTime a b
  have hs : 0<s := time_pos h
  have eq (u : ℝ) (hu : 0≤u) (hus : u≤ s) : f.xp z u=g.xp z u :=
    repelling_unique hu (fun v hv => by have d := sign_before h (hv.2.le.trans hus); rw [(sides a b).1,(sides a b).2]; exact ⟨d,neg_nonneg.mpr d⟩)
      (f.pos z) (g.pos z) ((f.xp0 z).trans (g.xp0 z).symm) (by rw [f.xp0]; exact hz)
  by_cases e : t≤ s
  · exact eq t ht e
  have e' := le_of_not_ge e
  apply inward_unique (G:=fun t => f.gp t z) (H:=fun t => g.gp t z) (l:=leftV 3 a b (-1/2) 0) (r:=rightV 3 a b (-1/2) 0) e' ((f.pos z).ac s t hs.le e') ((g.pos z).ac s t hs.le e') _ (eq s hs.le le_rfl)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,(f.pos z).ode s t hs.le e',(g.pos z).ode s t hs.le e'] with u hu x y
  have d := sign_after h hu.1
  refine ⟨?_,x,y⟩; rw [(sides a b).1,(sides a b).2];linarith

private theorem minus_unique_before {a b t z : ℝ} (h : b<a) (ht : 0≤t) (hu : t≤zeroTime a b)
    (f g : PathFamily 3 a b (-1/2) 0) : f.xm z t=g.xm z t := by
  apply inward_unique (G:=fun t => f.gm t z) (H:=fun t => g.gm t z) (l:=fun t => -leftV 3 a b (-1/2) 0 t) (r:=fun t => -rightV 3 a b (-1/2) 0 t) ht ((f.neg z).ac 0 t le_rfl ht) ((g.neg z).ac 0 t le_rfl ht) _ ((f.xm0 z).trans (g.xm0 z).symm)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,(f.neg z).ode 0 t le_rfl ht,(g.neg z).ode 0 t le_rfl ht] with u hm x y
  refine ⟨?_,x,y⟩; rw [(sides a b).1,(sides a b).2]
  have d := sign_before h (hm.2.trans hu); linarith

private theorem one_gate_eq {a b : ℝ} (h : b<a) (f g : PathFamily 3 a b (-1/2) 0) {T : ℝ} (ht : 0≤T) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ z : ℝ, f.gp t z=g.gp t z := by
  have nd : ∀ᵐ t : ℝ, leftV 3 a b (-1/2) 0 t ≠ rightV 3 a b (-1/2) 0 t := by
    filter_upwards [self_ne_ae (a:=a) (b:=b) (by norm_num : (3:ℝ)≠0) (by norm_num : (-1/2:ℝ)≠ -1)] with t hh
    unfold leftV rightV;intro e; apply hh;linarith
  apply (Measure.ae_ae_comm (p:=fun z t => f.gp t z=g.gp t z)
    (measurableSet_eq_fun (f.gp_meas.comp measurable_swap) (g.gp_meas.comp measurable_swap))).1
  filter_upwards [volume.ae_ne (0:ℝ)] with z hz
  exact gate_eq_on ht (f.pos z) (g.pos z) (fun u hu => plus_unique h hu.1 hz f g) nd

/-- Each extreme post-switch gate has the same value of g−g². The coefficient
therefore agrees even for rules assigning opposite release sides to every label. -/
theorem flux_unique {a b : ℝ} (hb : 0<b) (h : b<a) (f g : PathFamily 3 a b (-1/2) 0)
    (fi : Immediate f) (gi : Immediate g) :
    (fun t => projected (0*decay b t) (selfVelocity 3 a b (-1/2) t) (f.gp t) (f.gm t)) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => projected (0*decay b t) (selfVelocity 3 a b (-1/2) t) (g.gp t) (g.gm t)) := by
  let s := zeroTime a b
  have hs : 0<s := time_pos h
  have pre := flux_equal_window (by norm_num : (3:ℝ)≠0) (by norm_num : (-1/2:ℝ)≠ -1) hs.le f g (by
    filter_upwards [volume.ae_ne (0:ℝ)] with z hz
    exact ⟨fun u hu => plus_unique h hu.1 hz f g,fun u hu => minus_unique_before h hu.1 hu.2 f g⟩)
  have lift := (ae_restrict_iff' measurableSet_Ioc).1 pre
  apply eq_ae_positive
  intro T
  filter_upwards [one_gate_eq h f g (Nat.cast_nonneg T),ae_restrict_of_ae (μ:=volume) lift,ae_restrict_mem measurableSet_Ioc] with t hp before ht
  by_cases early : t≤ s
  · exact before ⟨ht.1,early⟩
  have late := lt_of_not_ge early
  have bin (v : PathFamily 3 a b (-1/2) 0) (vi : Immediate v) (z : ℝ) : (v.gm t z)^2=v.gm t z := by
    rcases lt_or_gt_of_ne (vi t late z) with n|p
    · rw [(v.gm_gate t ht.1.le z).2.2.1 n];norm_num
    · rw [(v.gm_gate t ht.1.le z).2.2.2 p];norm_num
  have iden (v : PathFamily 3 a b (-1/2) 0) :
      D 1 (v.gp t) (v.gm t) - D 2 (v.gp t) (v.gm t) =
      ∫ z, traceDensity 1 (v.gp t) (v.gm t) z - traceDensity 2 (v.gp t) (v.gm t) z := by
    have tube := v.tube (by norm_num) hb h.le ht.1
    exact (integral_sub (density_envelope (p:=1) tube (by decide)).1 (density_envelope (p:=2) tube (by decide)).1).symm
  change projected _ _ _ _=projected _ _ _ _
  simp only [projected,zero_mul,neg_zero,zero_add,iden]
  congr 1
  apply integral_congr_ae
  filter_upwards [hp] with z hz
  simp only [traceDensity,pow_one,bin f fi z,bin g gi z,hz]
  ring

end CircleFiniteWidth.ReLUImmediate
