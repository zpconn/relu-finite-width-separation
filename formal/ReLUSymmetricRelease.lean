module
public import ReLUFaceTracking
public import ReLUImmediate
import all ReLUImmediate
import all ReLUFaceStability
import all ReLUFaceRelease
import all ReLUFaceTracking
import all ReLUFacePrimitive
import all KappaPathTrace
import all KappaPositive
import all KappaLargeGrid
import Mathlib.Tactic

/-! The trapped slab and immediate-release modulus on the slow symmetric triple.
The two slab boundaries are the only thresholds relevant to the release estimate. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory CircleKink CircleKappa CircleKappaLargeGrid CircleThroughSelection
open CircleReLUFaceStability CircleFiniteWidth.ReLUFaceTracking
open CircleFiniteWidth.ReLUImmediate CircleFiniteWidth.ReLUResonance
open scoped Topology
namespace CircleFiniteWidth.ReLUSymmetricRelease

private theorem abs_ac {a b : ℝ} {X : ℝ → ℝ} (hx : AbsolutelyContinuousOnInterval X a b) :
    AbsolutelyContinuousOnInterval (fun t => |X t|) a b :=
  (show LipschitzWith 1 (fun x : ℝ => |x|) from LipschitzWith.of_dist_le_mul
    (fun x y => by simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y)).comp_absolutelyContinuousOnInterval hx

private theorem abs_ode {l r X : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (x : Window l r X a b 0) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),∃ g,GateAt (X t) g ∧ deriv (fun u => |X u|) t=(2*g-1)*normalVelocity (l t) (r t) g := by
  filter_upwards [x.ode,pos_diff hab x.ac] with t h pd
  obtain ⟨g,v,hg,hv,he⟩ := h
  have hd := (ReLUFacePrimitive.abs_gate hv pd hg).deriv
  rw [sub_eq_zero.mp (abs_nonpos_iff.mp he)] at hd
  exact ⟨g,hg,hd⟩

private theorem integral_speed_bound {v X : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (x : Window v (fun t => -v t) X a b 0) (hv : IntervalIntegrable v volume a b)
    (nn : ∀ᵐ t ∂volume.restrict (Ioc a b),0 ≤ v t) : |X b-X a| ≤ ∫ t in a..b,v t := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le (f:=deriv X) hab (g:=v) (by
    rw [←ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [x.ode,nn] with t h h0
    obtain ⟨g,w,hg,hw,he⟩ := h
    rw [Real.norm_eq_abs,hw.deriv,sub_eq_zero.mp (abs_nonpos_iff.mp he)]
    exact normal_abs hg.1 hg.2.1 ((abs_of_nonneg h0).le) (by simp [abs_of_nonneg h0])) hv
  rwa [x.ac.integral_deriv_eq_sub,Real.norm_eq_abs] at hi

private theorem positive_inward {v X : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (x : Window v (fun t => -v t) X a b 0) (hv : IntervalIntegrable v volume a b)
    (nn : ∀ᵐ t ∂volume.restrict (Ioc a b),0 ≤ v t) (hp : 0<X b) :
    |X b| = |X a|-(∫ t in a..b,v t) := by
  have allp (t : ℝ) (ht : t∈Icc a b) : 0<X t := by
    have h := pos_increment_hi (D:=0) ht.2 (x.restrict ht.1 ht.2 le_rfl) le_rfl
      (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_left ht.1)) (nn.mono fun t ht => by simp [ht]))
    by_contra! neg
    rw [max_eq_left hp.le,max_eq_right neg,zero_mul] at h;linarith
  have he := right_increment (D:=0) hab x hv.neg (fun t ht => allp t ⟨ht.1.le,ht.2⟩) (by simp)
  rw [add_zero,zero_mul] at he
  have eq := sub_eq_zero.mp (abs_nonpos_iff.mp he)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at eq
  rw [abs_of_pos hp,abs_of_pos (allp a ⟨le_rfl,hab⟩)]
  linarith

/-- Through capture, the modulus is exactly the positive part of the initial
distance minus the total available inward travel, for every selected trajectory. -/
theorem inward_modulus {v X : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (x : Window v (fun t => -v t) X a b 0) (hv : IntervalIntegrable v volume a b)
    (nn : ∀ᵐ t ∂volume.restrict (Ioc a b),0 ≤ v t) :
    |X b| = max (|X a|-(∫ t in a..b,v t)) 0 := by
  rcases lt_trichotomy (X b) 0 with neg|z|pos
  · have xx : Window v (fun t => -v t) (fun t => -X t) a b 0 := by simpa only [neg_neg] using x.reflect
    have eq := positive_inward hab xx hv nn (neg_pos.mpr neg)
    simp only [abs_neg] at eq
    rw [←eq,max_eq_left (abs_nonneg _)]
  · have bound := integral_speed_bound hab x hv nn
    rw [z,zero_sub,abs_neg] at bound
    simp [z,max_eq_right (sub_nonpos.mpr bound)]
  · have eq := positive_inward hab x hv nn pos
    rw [←eq,max_eq_left (abs_nonneg _)]

/-- On a symmetric outward face, an immediate-release branch accumulates
exactly the common outward modulus, independent of its departure side. -/
theorem immediate_modulus {v X : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (x : Window (fun t => -v t) v X a b 0) (iv : IntervalIntegrable v volume a b)
    (im : ∀ t∈Ioc a b,X t≠0) : |X b|=|X a|+(∫ t in a..b,v t) := by
  have eq : ∀ᵐ t ∂volume.restrict (Ioc a b),deriv (fun u => |X u|) t=v t := by
    filter_upwards [abs_ode hab x,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t h ht
    obtain ⟨g,hg,e⟩ := h
    rcases lt_or_gt_of_ne (im t ht) with hn|hp
    · simp [e,normalVelocity,hg.2.2.1 hn]
    · norm_num [e,normalVelocity,hg.2.2.2 hp]
  have hi := (integrated_error (E:=0) hab (abs_ac x.ac) iv (eq.mono (fun t h => by simp [h])))
  rw [zero_mul] at hi
  linarith [abs_nonpos_iff.mp hi]

theorem slow_center_plus {a b T : ℝ} (h : b<a) (ht : zeroTime a b ≤ T) (f : PathFamily 3 a b (-1/2) 0)
    {z : ℝ} (nz : z≠0) : Tracks (leftV 3 a b (-1/2) 0) (rightV 3 a b (-1/2) 0) (f.xp z) T := by
  let s := zeroTime a b
  apply track_two (s:=s) ⟨(time_pos h).le,ht⟩ (cont_left ..) (cont_right ..) (f.pos z)
  · apply Regular.repel _ (by rwa [f.xp0])
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht'
    rw [(sides a b).1,(sides a b).2]
    exact ⟨sign_before h ht'.2,neg_nonneg.mpr (sign_before h ht'.2)⟩
  · apply Regular.inward
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht'
    rw [(sides a b).1,(sides a b).2]
    exact (neg_nonpos.mpr (sign_after h ht'.1).le).trans (sign_after h ht'.1).le

private theorem w_cont (a b : ℝ) : Continuous (w a b) := by unfold w selfVelocity decay;fun_prop

def slabWidth (a b : ℝ) := ∫ t in (0:ℝ)..zeroTime a b,-w a b t

theorem center_before_modulus {a b t z : ℝ} (h : b<a) (ht : 0 ≤ t) (early : t ≤ zeroTime a b)
    (f : PathFamily 3 a b (-1/2) 0) :
    |f.xm z t|=max (|z|-(∫ u in (0:ℝ)..t,-w a b u)) 0 := by
  have x := of_characteristic (f.neg z) le_rfl ht
  simp only [(sides a b).1,(sides a b).2,neg_neg] at x
  have xx : Window (fun u => -w a b u) (fun u => - -w a b u) (f.xm z) 0 t 0 := by simpa only [neg_neg] using x
  rw [inward_modulus ht xx (w_cont a b |>.neg |>.intervalIntegrable 0 t)
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun u hu => neg_nonneg.mpr (sign_before h (hu.2.trans early)))),f.xm0]

theorem center_after_modulus {a b t z : ℝ} (h : b<a) (late : zeroTime a b ≤ t)
    (f : PathFamily 3 a b (-1/2) 0) (im : Immediate f) :
    |f.xm z t|=max (|z|-slabWidth a b) 0+(∫ u in zeroTime a b..t,w a b u) := by
  have x := of_characteristic (f.neg z) (time_pos h).le late
  simp only [(sides a b).1,(sides a b).2,neg_neg] at x
  rw [immediate_modulus late x ((w_cont a b).intervalIntegrable _ _) (fun u hu => im u hu.1 z),
    center_before_modulus h (time_pos h).le le_rfl f]
  rfl

/-- Off the closed trapped slab the ordinary two-window comparison applies. -/
theorem slow_center_outside {a b T z : ℝ} (h : b<a) (ht : zeroTime a b ≤ T)
    (f : PathFamily 3 a b (-1/2) 0) (exterior : slabWidth a b < |z|) :
    Tracks (fun t => -leftV 3 a b (-1/2) 0 t) (fun t => -rightV 3 a b (-1/2) 0 t) (f.xm z) T := by
  apply track_two (s:=zeroTime a b) ⟨(time_pos h).le,ht⟩ (cont_left ..).neg (cont_right ..).neg (f.neg z)
  · apply Regular.inward
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht'
    simp only [(sides a b).1,(sides a b).2,Pi.neg_apply,neg_neg]
    exact (sign_before h ht'.2).trans (neg_nonneg.mpr (sign_before h ht'.2))
  · apply Regular.repel
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht'
      simp only [(sides a b).1,(sides a b).2,Pi.neg_apply,neg_neg]
      exact ⟨neg_nonpos.mpr (sign_after h ht'.1).le,(sign_after h ht'.1).le⟩
    · apply abs_pos.mp
      rw [center_before_modulus h (time_pos h).le le_rfl f]
      exact (sub_pos.mpr exterior).trans_le (le_max_left _ _)

private theorem capture_right_integral {v X : ℝ → ℝ} {a b E : ℝ} (hab : a ≤ b)
    (x : Window v (fun t => -v t) X a b E) (hv : IntervalIntegrable v volume a b)
    (margin : ∀ᵐ t ∂volume.restrict (Ioc a b),E ≤ v t) (travel : X a+E*(b-a) ≤ ∫ t in a..b,v t) :
    X b ≤ 0 := by
  by_contra! pos
  have allp (t) (ht : t∈Icc a b) : 0 < X t := by
    have h := pos_increment_hi (D:=0) ht.2 (x.restrict ht.1 ht.2 le_rfl) le_rfl
      (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_left ht.1)) (margin.mono fun t ht => by linarith))
    by_contra! neg
    rw [max_eq_left pos.le,max_eq_right neg,zero_mul] at h;linarith
  have he := right_increment (D:=0) hab x hv.neg (fun t ht => allp t ⟨ht.1.le,ht.2⟩) (by simp)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg,add_zero] at he
  linarith [(abs_le.mp he).2]

theorem capture_integrated {v X : ℝ → ℝ} {a b E : ℝ} (hab : a ≤ b)
    (x : Window v (fun t => -v t) X a b E) (hv : IntervalIntegrable v volume a b)
    (margin : ∀ᵐ t ∂volume.restrict (Ioc a b),E ≤ v t) (travel : |X a|+E*(b-a) ≤ ∫ t in a..b,v t) :
    X b=0 := by
  have p := capture_right_integral hab x hv margin (by linarith [le_abs_self (X a)])
  have xx : Window v (fun t => -v t) (fun t => -X t) a b E := by simpa only [neg_neg] using x.reflect
  have q := capture_right_integral hab xx hv margin (by linarith [neg_le_abs (X a)])
  change -X b ≤ 0 at q
  linarith

private theorem strict_pre {a b t : ℝ} (h : b<a) (ht : t<zeroTime a b) : w a b t<0 := by
  rw [w_eq,residual_factor]
  have expgt : exp (-(a-b)*zeroTime a b)<exp (-(a-b)*t) := exp_lt_exp.mpr (mul_lt_mul_of_neg_left ht (by linarith))
  rw [root_exp h] at expgt
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr expgt)) (by norm_num)

private theorem interior_cut {a b z : ℝ} (h : b<a) (interior : |z| < slabWidth a b) :
    ∃ s,0<s ∧ s<zeroTime a b ∧ |z| < ∫ t in (0:ℝ)..s,-w a b t := by
  let T := zeroTime a b
  let A := fun s : ℝ => ∫ t in (0:ℝ)..s,-w a b t
  have hc : Continuous A := intervalIntegral.continuous_primitive (fun p q => (w_cont a b).neg.intervalIntegrable p q) 0
  have ev : ∀ᶠ t in 𝓝 T, |z| < A t := hc.continuousAt.eventually_const_lt interior
  obtain ⟨δ,hd,bound⟩ := Metric.eventually_nhds_iff.mp ev
  have hh : 0<T := time_pos h
  let s := T-min δ T/2
  have ds : 0 < min δ T := lt_min hd hh
  have st : s<T := by dsimp [s];linarith
  refine ⟨s,by dsimp [s];linarith [min_le_right δ T],st,bound ?_⟩
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr st)]
  dsimp [s];linarith [min_le_left δ T]

/-- Every label strictly inside the reference trapped slab reaches zero exactly by
the first *physical* root with eventual certainty along any deterministic convergent
sequence of residuals. No relative precision at the microscopic root gap is used. -/
theorem capture_at_split {a b z T : ℝ} (h : b<a) (interior : |z| < slabWidth a b)
    {l r X : ℕ → ℝ → ℝ} {E p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 (zeroTime a b))) (he : Tendsto E atTop (𝓝 0))
    (init : Tendsto (fun n => X n 0) atTop (𝓝 z)) (ord : ∀ n,p n ≤ T)
    (approx : ∀ n, Window (fun t => -w a b t) (w a b) (X n) 0 (zeroTime a b) (E n))
    (actual : ∀ n,Window (l n) (r n) (X n) 0 T 0)
    (inward : ∀ n,∀ᵐ t ∂volume.restrict (Ioc 0 (p n)), 0 ≤ l n t ∧ r n t ≤ 0) :
    ∀ᶠ n in atTop,X n (p n)=0 := by
  obtain ⟨s,hs,st,m⟩ := interior_cut h interior
  let v := fun t => -w a b t
  have cv : Continuous v := (w_cont a b).neg
  obtain ⟨u,hu,small⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs.le) cv.continuousOn
  have vu : 0<v u := neg_pos.mpr (strict_pre h (hu.2.trans_lt st))
  have inequality : Tendsto (fun n => |X n 0|+E n*s) atTop (𝓝 |z|) := by simpa using init.abs.add (he.mul_const s)
  filter_upwards [inequality.eventually_lt_const m, he.eventually_lt_const vu,hp.eventually_const_lt st] with n hn en sn
  have eq_s : X n s=0 := by
    have w' : Window v (fun t => -v t) (X n) 0 s (E n) := by
      simpa only [v,neg_neg] using (approx n).restrict le_rfl hs.le st.le
    apply capture_integrated hs.le w' (cv.intervalIntegrable 0 s)
    · exact (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun t ht => en.le.trans (small ⟨ht.1.le,ht.2⟩))
    · simpa only [sub_zero] using hn.le
  apply capture_of_inward (d:=0) sn.le ((actual n).restrict hs.le sn.le (ord n)) le_rfl
  · exact ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_left hs.le)) ((inward n).mono fun t h => by simpa using h)
  · simp [eq_s]

/-- Data on the ordered zeros of the *finite-network* velocities. The two root
times and the release direction may vary with the network. -/
structure SplitFields (v l r : ℝ → ℝ) (p q T V D : ℝ) : Prop where
  start : 0 ≤ p
  separated : p < q
  stop : q ≤ T
  left : ContinuousOn l (Icc p q)
  right : ContinuousOn r (Icc p q)
  transit : Bridge l r p q
  bounded : ∀ᵐ t ∂volume.restrict (Ioc p q), |l t| ≤ V ∧ |r t| ≤ V
  inward : ∀ᵐ t ∂volume.restrict (Ioc 0 p), 0 ≤ l t ∧ r t ≤ 0
  outward : ∀ᵐ t ∂volume.restrict (Ioc q T), l t ≤ 0 ∧ 0 ≤ r t
  error : ∀ᵐ t ∂volume.restrict (Ioc q T), |-l t-v t| ≤ D ∧ |r t-v t| ≤ D

/-- For almost every initial normal label, every admissible physical branch
on a sequence with split roots converges in terminal modulus to *every*
immediate-release population reference. The common limiting output is explicit.
The selected exit sign may fail to converge. -/
theorem slow_center_release_tracking {a b T : ℝ} (h : b<a) (late : zeroTime a b ≤ T)
    (f : PathFamily 3 a b (-1/2) 0) (im : Immediate f) :
    ∀ᵐ z : ℝ, ∀ {l r X : ℕ → ℝ → ℝ} {p q E D : ℕ → ℝ} {V : ℝ},
      (∀ n,Window (l n) (r n) (X n) 0 T 0) →
      (∀ n,Window (fun t => -w a b t) (w a b) (X n) 0 T (E n)) →
      (∀ n,SplitFields (w a b) (l n) (r n) (p n) (q n) T V (D n)) →
      Tendsto p atTop (𝓝 (zeroTime a b)) → Tendsto q atTop (𝓝 (zeroTime a b)) →
      (∀ n,0 ≤ E n) → Tendsto E atTop (𝓝 0) → Tendsto D atTop (𝓝 0) →
      Tendsto (fun n => X n 0) atTop (𝓝 z) →
      Tendsto (fun n => |X n T|) atTop (𝓝 |f.xm z T|) := by
  filter_upwards [volume.ae_ne (slabWidth a b),volume.ae_ne (-slabWidth a b)] with z hn hp
  intro l r X p q E D V actual approx fields hP hQ nn e d init
  have avoid : |z| ≠ slabWidth a b := by
    rcases le_or_gt 0 z with hz|hz
    · rwa [abs_of_nonneg hz]
    · rw [abs_of_neg hz];exact fun eq => hp (neg_eq_iff_eq_neg.mp eq)
  rcases lt_or_gt_of_ne avoid with interior|exterior
  · have capt := capture_at_split h interior hP e init
      (fun n => (fields n).separated.le.trans (fields n).stop)
      (fun n => (approx n).restrict le_rfl (time_pos h).le late) actual (fun n => (fields n).inward)
    obtain ⟨k,hk⟩ := eventually_atTop.mp capt
    rw [center_after_modulus h late f im,max_eq_right (sub_nonpos.mpr interior.le),zero_add]
    apply (tendsto_add_atTop_iff_nat k).mp
    let j := fun n : ℕ => n+k
    exact resonant_release_convergence (p:=p ∘ j) (q:=q ∘ j) (D:=D ∘ j) (l:=fun n => l (j n)) (r:=fun n => r (j n))
      (X:=fun n => X (j n)) (hP.comp (tendsto_add_atTop_nat k)) (hQ.comp (tendsto_add_atTop_nat k))
      (d.comp (tendsto_add_atTop_nat k)) (w_cont a b) (fun n => ⟨(fields (j n)).separated,(fields (j n)).stop⟩)
      (fun n => (actual (j n)).restrict (fields (j n)).start ((fields (j n)).separated.le.trans (fields (j n)).stop) le_rfl)
      (fun n => hk (j n) (by dsimp [j];omega)) (fun n => (fields (j n)).left) (fun n => (fields (j n)).right)
      (fun n => (fields (j n)).transit) (fun n => (fields (j n)).bounded) (fun n => (fields (j n)).outward)
      (fun n => (fields (j n)).error)
  · have tr := slow_center_outside h late f exterior
    simp only [(sides a b).1,(sides a b).2,neg_neg] at tr
    exact (tr X E approx nn e (by simpa only [f.xm0] using init) T ⟨(time_pos h).le.trans late,le_rfl⟩).abs

end CircleFiniteWidth.ReLUSymmetricRelease
