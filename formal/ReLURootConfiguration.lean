module
public import ReLUPhysicalRoots
public import ReLUSymmetricRelease
import all ReLUResonance
import all ReLUImmediate
import all ReLUResonanceRelease
import all ReLUPreRelease
import all ReLUPhysicalRoots
import Mathlib.Tactic

/-! Exact inward, through and outward sign configuration of the captured
branch. The actual order of the two split roots selects the exiting side. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open CircleFiniteWidth.ReLUPhysicalRoots CircleFiniteWidth.ReLUResonance
open CircleFiniteWidth.ReLUResonanceRoots CircleReLUFaceStability
namespace CircleFiniteWidth.ReLURootConfiguration

theorem residual_sign {s t u : ℝ} (ord : t<s) :
    (u<zeroTime s t → R s t u<0) ∧ (zeroTime s t<u → 0<R s t u) := by
  rw [residual_factor,←root_exp ord]
  constructor <;> intro h
  · apply mul_neg_of_pos_of_neg (exp_pos _)
    apply sub_neg.mpr;apply exp_lt_exp.mpr
    exact mul_lt_mul_of_neg_left h (neg_neg_of_pos (sub_pos.mpr ord))
  · apply mul_pos (exp_pos _)
    apply sub_pos.mpr;apply exp_lt_exp.mpr
    exact mul_lt_mul_of_neg_left h (neg_neg_of_pos (sub_pos.mpr ord))

/-- Outside a fixed neighborhood of release there is a uniform nonzero
velocity margin on any specified finite observation horizon. -/
theorem away_from_root {d H : ℝ} (hd : 0<d) (hlo : 0≤T-d) (hhi : T+d≤H) :
    ∃ m>0, (∀ t∈Icc 0 (T-d), R a b t ≤ -m) ∧ (∀ t∈Icc (T+d) H, m ≤ R a b t) := by
  have cR : Continuous (R a b) := by unfold R;fun_prop
  obtain ⟨lo,hloI,lomax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlo) cR.continuousOn
  obtain ⟨hi,hhiI,himin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hhi) cR.continuousOn
  have ls : R a b lo<0 := (residual_sign rate_orders.1).1 (by change lo<T;linarith [hloI.2])
  have hs : 0<R a b hi := (residual_sign rate_orders.1).2 (by change T<hi;linarith [hhiI.1])
  refine ⟨min (-R a b lo) (R a b hi),lt_min (neg_pos.mpr ls) hs,?_,?_⟩
  · intro t ht
    exact (lomax ht).trans (by linarith only [min_le_left (-R a b lo) (R a b hi)])
  · intro t ht;exact (min_le_right ..).trans (himin ht)

/-- Uniform tracking of the actual two residual combinations outside the root
window and strict increase inside it rule out delayed exits. On any strictly
captured finite sample the normal readout multiplier is negative. -/
theorem sign_phases {f h c : ℝ→ℝ} {d H m p q : ℝ} (hpq : p<q)
    (hp : p∈Icc (T-d) (T+d)) (hq : q∈Icc (T-d) (T+d)) (ht0 : 0≤T-d) (htH : T+d≤H)
    (hf : StrictMonoOn f (Icc (T-d) (T+d))) (hh : StrictMonoOn h (Icc (T-d) (T+d)))
    (negc : ∀t∈Icc 0 H,c t<0) (roots : (f p=0 ∧ h q=0) ∨ (h p=0 ∧ f q=0))
    (left : ∀t∈Icc 0 (T-d), R a b t ≤ -m) (right : ∀t∈Icc (T+d) H,m ≤ R a b t)
    (close : ∀t∈Icc 0 H, abs (f t-R a b t) ≤ m ∧ abs (h t-R a b t) ≤ m) :
    (∀t∈Icc 0 p, 0≤c t*f t ∧ -(c t*h t)≤0) ∧
    Bridge (fun t => c t*f t) (fun t => -(c t*h t)) p q ∧
    (∀t∈Icc q H, c t*f t≤0 ∧ 0≤ -(c t*h t)) := by
  have inc : Icc p q ⊆ Icc (T-d) (T+d) := Icc_subset_Icc hp.1 hq.2
  have full : Icc (T-d) (T+d) ⊆ Icc 0 H := Icc_subset_Icc ht0 htH
  refine ⟨?_,split_residual_roots hpq (hf.mono inc) (hh.mono inc) (Or.inr (fun t ht => negc t (full (inc ht)))) roots,?_⟩
  · intro t ht
    have tfull : t∈Icc 0 H := ⟨ht.1,ht.2.trans (full hp).2⟩
    have n : f t≤0 ∧ h t≤0 := by
      rcases le_total t (T-d) with hleft|tleft
      · obtain ⟨e,j⟩ := close t tfull
        constructor <;> linarith only [left t ⟨ht.1,hleft⟩,(abs_le.mp e).2,(abs_le.mp j).2]
      · have it : t∈Icc (T-d) (T+d) := ⟨tleft,ht.2.trans hp.2⟩
        rcases roots with ⟨fp,hq'⟩|⟨hp',fq⟩
        · exact ⟨(hf.monotoneOn it hp ht.2).trans_eq fp,(hh.monotoneOn it hq (ht.2.trans hpq.le)).trans_eq hq'⟩
        · exact ⟨(hf.monotoneOn it hq (ht.2.trans hpq.le)).trans_eq fq,(hh.monotoneOn it hp ht.2).trans_eq hp'⟩
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (negc t tfull).le n.1,neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos (negc t tfull).le n.2)⟩
  · intro t ht
    have tfull : t∈Icc 0 H := ⟨(full hq).1.trans ht.1,ht.2⟩
    have n : 0≤f t ∧ 0≤h t := by
      rcases le_total (T+d) t with tright|hright
      · obtain ⟨e,j⟩ := close t tfull
        constructor <;> linarith only [right t ⟨tright,ht.2⟩,(abs_le.mp e).1,(abs_le.mp j).1]
      · have it : t∈Icc (T-d) (T+d) := ⟨hq.1.trans ht.1,hright⟩
        rcases roots with ⟨fp,hq'⟩|⟨hp',fq⟩
        · exact ⟨fp ▸ hf.monotoneOn hp it (hpq.le.trans ht.1),hq' ▸ hh.monotoneOn hq it ht.1⟩
        · exact ⟨fq ▸ hf.monotoneOn hq it ht.1,hp' ▸ hh.monotoneOn hp it (hpq.le.trans ht.1)⟩
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (negc t tfull).le n.1,neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (negc t tfull).le n.2)⟩

/-- Both outgoing absolute speeds converge to R/6, whichever ordering selects
the side. The actual readout multiplier is negative for captured marks. -/
theorem equal_outgoing_modulus {c f h r C e q : ℝ} (hc : |c|≤C)
    (hc' : |c+1/6|≤q) (hf : |f-r|≤e) (hh : |h-r|≤e) :
    |-(c*f)-r/6|≤C*e+q*|r| ∧ |-(c*h)-r/6|≤C*e+q*|r| := by
  have bound (u : ℝ) (hu : |u-r|≤e) : |-(c*u)-r/6|≤C*e+q*|r| := by
    rw [show -(c*u)-r/6= -c*(u-r) + -(c+1/6)*r by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_neg,abs_neg]
    exact add_le_add (mul_le_mul hc hu (abs_nonneg _) ((abs_nonneg _).trans hc))
      (mul_le_mul_of_nonneg_right hc' (abs_nonneg _))
  exact ⟨bound f hf,bound h hh⟩


theorem residual_abs {t : ℝ} (ht : 0≤t) : |R a b t|≤2 := by
  have ha : 0<a := by have h := N3RateData.slow_bounds;change 0<N3RateData.rate0 (1/2);linarith [h.1]
  have hb : 0<b := by have h := N3RateData.slow_bounds;change 0<N3RateData.rate1 (1/2);linarith [h.2.2.1]
  have h (u : ℝ) (hu : 0<u) : exp (-u*t)≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) ht)
  unfold R
  rw [abs_le]
  constructor <;> linarith [h a ha,h b hb,exp_pos (-a*t),exp_pos (-b*t)]

/-- Direct instantiation of the criteria used by the captured-slab release
theorem, with the two exact signed physical normal speeds on the full horizon. -/
theorem split_fields {f h c : ℝ→ℝ} {d H m p q e j : ℝ} (hpq : p<q)
    (hp : p∈Icc (T-d) (T+d)) (hq : q∈Icc (T-d) (T+d)) (ht0 : 0≤T-d) (htH : T+d≤H)
    (hf : StrictMonoOn f (Icc (T-d) (T+d))) (hh : StrictMonoOn h (Icc (T-d) (T+d)))
    (contc : ContinuousOn c (Icc 0 H)) (contf : ContinuousOn f (Icc 0 H)) (conth : ContinuousOn h (Icc 0 H))
    (negc : ∀t∈Icc 0 H,c t<0) (roots : (f p=0 ∧ h q=0) ∨ (h p=0 ∧ f q=0))
    (left : ∀t∈Icc 0 (T-d), R a b t≤-m) (right : ∀t∈Icc (T+d) H,m≤R a b t)
    (em : e ≤ m) (small : e≤1) (close : ∀t∈Icc 0 H, abs (f t-R a b t) ≤ e ∧ abs (h t-R a b t) ≤ e)
    (cj : ∀t∈Icc 0 H, abs (c t) ≤ 1 ∧ abs (c t+1/6) ≤ j) :
    ReLUSymmetricRelease.SplitFields (ReLUImmediate.w a b)
      (fun t => c t*f t) (fun t => -(c t*h t)) p q H 3 (e+2*j) := by
  have HP := sign_phases hpq hp hq ht0 htH hf hh negc roots left right
    (fun t ht => ⟨((close t ht).1.trans em),((close t ht).2.trans em)⟩)
  have p0 := ht0.trans hp.1
  have qH := hq.2.trans htH
  have J : Icc p q ⊆ Icc 0 H := Icc_subset_Icc p0 qH
  refine ⟨p0,hpq,qH,(contc.mul contf).mono J,((contc.mul conth).neg).mono J,HP.2.1,?_,?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    have ft := J ⟨ht.1.le,ht.2⟩
    have A (u : ℝ) (hu : |u-R a b t|≤e) : |c t*u|≤3 := by
      have tr := abs_sub_le (u) (R a b t) 0
      simp only [sub_zero] at tr
      rw [abs_mul]
      calc _ ≤ 1*|u| := mul_le_mul_of_nonneg_right (cj t ft).1 (abs_nonneg _)
           _ ≤ 3 := by linarith only [tr,hu,residual_abs ft.1,small]
    exact ⟨A _ (close t ft).1, by rw [abs_neg];exact A _ (close t ft).2⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht using HP.1 t ⟨ht.1.le,ht.2⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht using HP.2.2 t ⟨ht.1.le,ht.2⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    have ft : t∈Icc 0 H := ⟨(p0.trans hpq.le).trans ht.1.le,ht.2⟩
    have aj := (abs_nonneg _).trans (cj t ft).2
    have ub := equal_outgoing_modulus (cj t ft).1 (cj t ft).2 (close t ft).1 (close t ft).2
    have bj := mul_le_mul_of_nonneg_left (residual_abs ft.1) aj
    have w : ReLUImmediate.w a b t = R a b t/6 := ReLUImmediate.w_eq _ _ _
    rw [w]
    exact ⟨ub.1.trans (by linarith only [bj]),ub.2.trans (by linarith only [bj])⟩

end CircleFiniteWidth.ReLURootConfiguration
