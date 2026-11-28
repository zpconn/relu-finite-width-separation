module
public import ReLUFaceStability
import all ReLUFaceStability
import Mathlib.Tactic

/-! Capture and release across split zeros of opposing physical normal velocities. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory CircleKink
open scoped Topology
namespace CircleReLUFaceStability

theorem Window.restrict {l r X : ℝ → ℝ} {a b s t E : ℝ} (x : Window l r X a b E)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) : Window l r X s t E := by
  refine ⟨x.ac.mono ?_,ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc has htb)) x.ode⟩
  rw [uIcc_of_le hst,uIcc_of_le (has.trans (hst.trans htb))]
  exact Icc_subset_Icc has htb

private theorem mono_int {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), f t ≤ g t) :
    (∫ t in a..b,f t) ≤ ∫ t in a..b,g t := by
  simp only [intervalIntegral.integral_of_le hab]
  exact integral_mono_ae hf.1 hg.1 h

theorem integrated_error {X w : ℝ → ℝ} {a b E : ℝ} (hab : a ≤ b)
    (hx : AbsolutelyContinuousOnInterval X a b) (hw : IntervalIntegrable w volume a b)
    (he : ∀ᵐ t ∂volume.restrict (Ioc a b), |deriv X t-w t| ≤ E) :
    |(X b-X a)-(∫ t in a..b,w t)| ≤ E*(b-a) := by
  rw [←hx.integral_deriv_eq_sub,←intervalIntegral.integral_sub hx.intervalIntegrable_deriv hw]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a:=a) (b:=b)
    (f:=fun t => deriv X t-w t) (C:=E) (by
      rw [uIoc_of_le hab,←ae_restrict_iff' measurableSet_Ioc]
      simpa only [Real.norm_eq_abs] using he)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using h

private theorem pos_slope {l r X : ℝ → ℝ} {a b E : ℝ} (hab : a ≤ b)
    (x : Window l r X a b E) : ∀ᵐ t ∂volume.restrict (Ioc a b),
      (0 < X t ∧ |deriv (fun u => max (X u) 0) t-r t| ≤ E) ∨
      deriv (fun u => max (X u) 0) t=0 := by
  filter_upwards [x.ode,pos_diff hab x.ac] with t ht pd
  obtain ⟨g,v,hg,hv,he⟩ := ht
  by_cases hp : 0 < X t
  · have hg1 := hg.2.2.2 hp
    left; refine ⟨hp,?_⟩
    rw [(relu_deriv hv pd hg).deriv,hg1,one_mul]
    simpa [normalVelocity,hg1] using he
  · right
    have gate : GateAt (X t) 0 := ⟨le_rfl,by norm_num,fun _ => rfl,fun h => (hp h).elim⟩
    rw [(relu_deriv hv pd gate).deriv,zero_mul]

private theorem pos_increment_lo {l r X : ℝ → ℝ} {a b E D : ℝ} (hab : a ≤ b)
    (x : Window l r X a b E) (hD : D ≤ 0)
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), D ≤ r t-E) :
    D*(b-a) ≤ max (X b) 0-max (X a) 0 := by
  have ac := pos_ac x.ac
  have hi := mono_int hab (intervalIntegrable_const (c:=D)) ac.intervalIntegrable_deriv (by
    filter_upwards [pos_slope hab x,h] with t ht hd
    rcases ht with ⟨_,ht⟩|ht
    · linarith [(abs_le.mp ht).1]
    · simpa only [ht] using hD)
  rw [ac.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hi
  exact hi

private theorem pos_increment_hi {l r X : ℝ → ℝ} {a b E D : ℝ} (hab : a ≤ b)
    (x : Window l r X a b E) (hD : 0 ≤ D)
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), r t+E ≤ D) :
    max (X b) 0-max (X a) 0 ≤ D*(b-a) := by
  have ac := pos_ac x.ac
  have hi := mono_int hab ac.intervalIntegrable_deriv (intervalIntegrable_const (c:=D)) (by
    filter_upwards [pos_slope hab x,h] with t ht hd
    rcases ht with ⟨_,ht⟩|ht
    · linarith [(abs_le.mp ht).2]
    · simpa only [ht] using hD)
  rw [ac.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hi
  exact hi

/-- Nonzero labels retain their side throughout an outward window, also under small
additive errors. A zero side speed is allowed. -/
theorem positive_persists {l r X : ℝ → ℝ} {a b E : ℝ} (_hab : a ≤ b)
    (x : Window l r X a b E) (hE : 0 ≤ E)
    (hr : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ r t) (margin : E*(b-a)<X a) :
    ∀ t ∈ Icc a b, 0<X t := by
  intro t ht
  have h := pos_increment_lo (D:=-E) ht.1 (x.restrict le_rfl ht.1 ht.2) (neg_nonpos.mpr hE)
    (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht.2)) (hr.mono fun t hs => by linarith))
  by_contra! hneg
  rw [max_eq_right hneg] at h
  nlinarith [le_max_left (X a) 0,mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hE]

theorem right_increment {l r X w : ℝ → ℝ} {a b E D : ℝ} (hab : a ≤ b)
    (x : Window l r X a b E) (hw : IntervalIntegrable w volume a b)
    (pos : ∀ t ∈ Ioc a b, 0 < X t)
    (err : ∀ᵐ t ∂volume.restrict (Ioc a b), |r t-w t| ≤ D) :
    |(X b-X a)-(∫ t in a..b,w t)| ≤ (E+D)*(b-a) := by
  apply integrated_error hab x.ac hw
  filter_upwards [x.ode,err,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t h he hm
  obtain ⟨g,v,hg,hv,hh⟩ := h
  have q : |v-r t| ≤ E := by simpa [normalVelocity,hg.2.2.2 (pos t hm)] using hh
  rw [hv.deriv]
  exact (abs_sub_le _ _ _).trans (add_le_add q he)

private theorem capture_pos {l r X : ℝ → ℝ} {a b E d : ℝ} (hab : a ≤ b)
    (x : Window l r X a b E) (hd : 0 ≤ d)
    (hr : ∀ᵐ t ∂volume.restrict (Ioc a b), r t+E ≤ -d)
    (budget : X a ≤ d*(b-a)) : X b ≤ 0 := by
  by_contra! hp
  have pos (t : ℝ) (ht : t ∈ Icc a b) : 0 < X t := by
    have s := pos_increment_hi (D:=0) ht.2 (x.restrict ht.1 ht.2 le_rfl) le_rfl
      (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_left ht.1)) (hr.mono fun u hu => by linarith))
    rw [max_eq_left hp.le,zero_mul] at s
    by_contra! hn
    rw [max_eq_right hn] at s;linarith
  have h := mono_int hab x.ac.intervalIntegrable_deriv (intervalIntegrable_const (c:=-d)) (by
    filter_upwards [x.ode,hr,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t h he ht
    obtain ⟨g,v,hg,hv,hh⟩ := h
    have q : |v-r t| ≤ E := by simpa [normalVelocity,hg.2.2.2 (pos t ⟨ht.1.le,ht.2⟩)] using hh
    rw [hv.deriv];linarith [(abs_le.mp q).2])
  rw [x.ac.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul] at h
  nlinarith

/-- A strictly attracting window captures every branch within its displacement budget.
At rate zero this also proves persistence of a branch already on a weak attracting face. -/
theorem capture_of_inward {l r X : ℝ → ℝ} {a b E d : ℝ} (hab : a ≤ b)
    (x : Window l r X a b E) (hd : 0 ≤ d)
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), d ≤ l t-E ∧ r t+E ≤ -d)
    (budget : |X a| ≤ d*(b-a)) : X b=0 := by
  have a1 := capture_pos hab x hd (h.mono fun _ ht => ht.2) ((le_abs_self _).trans budget)
  have a2 := capture_pos hab x.reflect hd (h.mono fun t ht => by linarith [ht.1])
    (by exact (neg_le_abs _).trans budget)
  change -X b ≤ 0 at a2;linarith


private theorem normal_lower {l r g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) :
    min l r ≤ normalVelocity l r g := by
  unfold normalVelocity
  nlinarith only [mul_le_mul_of_nonneg_left (min_le_left l r) (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left (min_le_right l r) h0]

private theorem normal_abs {l r g V : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) (hl : |l| ≤ V) (hr : |r| ≤ V) :
    |normalVelocity l r g| ≤ V := by
  unfold normalVelocity
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg h0]
  nlinarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h1), mul_le_mul_of_nonneg_left hr h0]

/-- When both velocities point through the face on a nonempty interval between roots,
every exact Clarke branch moves strictly toward that same side. -/
theorem bridge_positive {l r X : ℝ → ℝ} {p q : ℝ} (hpq : p<q)
    (x : Window l r X p q 0) (hc : ContinuousOn (fun t => min (l t) (r t)) (Icc p q))
    (h0 : ∀ t ∈ Ioc p q, 0 ≤ min (l t) (r t))
    (hp : ∃ t ∈ Icc p q, 0 < min (l t) (r t)) : X p<X q := by
  have hi := hc.intervalIntegrable_of_Icc (μ:=volume) hpq.le
  have h := mono_int hpq.le hi x.ac.intervalIntegrable_deriv (by
    filter_upwards [x.ode] with t h
    obtain ⟨g,v,hg,hv,he⟩ := h
    rw [hv.deriv,sub_eq_zero.mp (abs_nonpos_iff.mp he)]
    exact normal_lower hg.1 hg.2.1)
  rw [x.ac.integral_deriv_eq_sub] at h
  linarith [intervalIntegral.integral_pos hpq hc h0 hp]

theorem bridge_displacement {l r X : ℝ → ℝ} {p q V : ℝ} (hpq : p ≤ q)
    (x : Window l r X p q 0)
    (h : ∀ᵐ t ∂volume.restrict (Ioc p q), |l t| ≤ V ∧ |r t| ≤ V) :
    |X q-X p| ≤ V*(q-p) := by
  have hi := integrated_error (w:=fun _ => 0) hpq x.ac intervalIntegrable_const (by
    filter_upwards [x.ode,h] with t hx ht
    obtain ⟨g,v,hg,hv,he⟩ := hx
    rw [hv.deriv,sub_zero,sub_eq_zero.mp (abs_nonpos_iff.mp he)]
    exact normal_abs hg.1 hg.2.1 ht.1 ht.2)
  simpa only [intervalIntegral.integral_zero,sub_zero] using hi

/-- Two close roots can select either sign. The endpoint modulus is stable if the outgoing
speeds have the same limiting modulus. The released value may be arbitrarily small. -/
theorem outgoing_modulus {l r X w : ℝ → ℝ} {q T D : ℝ} (hqt : q ≤ T)
    (x : Window l r X q T 0) (hw : IntervalIntegrable w volume q T)
    (hr : ∀ᵐ t ∂volume.restrict (Ioc q T), l t ≤ 0 ∧ 0 ≤ r t)
    (err : ∀ᵐ t ∂volume.restrict (Ioc q T), |-l t-w t| ≤ D ∧ |r t-w t| ≤ D)
    (released : X q ≠ 0) : |(|X T|-|X q|)-(∫ t in q..T,w t)| ≤ D*(T-q) := by
  rcases lt_or_gt_of_ne released with hn|hp
  · have allp := positive_persists hqt x.reflect le_rfl (hr.mono fun t h => neg_nonneg.mpr h.1)
      (by simpa using neg_pos.mpr hn)
    have bound := right_increment hqt x.reflect hw (fun t ht => allp t ⟨ht.1.le,ht.2⟩) (err.mono fun t h => h.1)
    have ht : X T<0 := neg_pos.mp (allp T ⟨hqt,le_rfl⟩)
    simpa only [abs_of_neg ht,abs_of_neg hn,zero_add] using bound
  · have allp := positive_persists hqt x le_rfl (hr.mono fun t h => h.2) (by simpa using hp)
    have bound := right_increment hqt x hw (fun t ht => allp t ⟨ht.1.le,ht.2⟩) (err.mono fun t h => h.2)
    have ht := allp T ⟨hqt,le_rfl⟩
    simpa only [abs_of_pos ht,abs_of_pos hp,zero_add] using bound

/-- Either order of split roots under a common sign change. -/
def Bridge (l r : ℝ → ℝ) (p q : ℝ) : Prop :=
  (∀ t ∈ Ioc p q, 0 ≤ min (l t) (r t)) ∧ (∃ t ∈ Icc p q, 0 < min (l t) (r t)) ∨
  (∀ t ∈ Ioc p q, 0 ≤ min (-r t) (-l t)) ∧ (∃ t ∈ Icc p q, 0 < min (-r t) (-l t))

theorem resonant_release_bound {l r X w : ℝ → ℝ} {p q T D V : ℝ} (hpq : p<q) (hqt : q ≤ T)
    (x : Window l r X p T 0) (captured : X p=0)
    (hl : ContinuousOn l (Icc p q)) (hr : ContinuousOn r (Icc p q)) (split : Bridge l r p q)
    (hv : ∀ᵐ t ∂volume.restrict (Ioc p q), |l t| ≤ V ∧ |r t| ≤ V)
    (hw : IntervalIntegrable w volume q T)
    (outward : ∀ᵐ t ∂volume.restrict (Ioc q T), l t ≤ 0 ∧ 0 ≤ r t)
    (err : ∀ᵐ t ∂volume.restrict (Ioc q T), |-l t-w t| ≤ D ∧ |r t-w t| ≤ D) :
    |(|X T|)-(∫ t in q..T,w t)| ≤ V*(q-p)+D*(T-q) := by
  have near := x.restrict le_rfl hpq.le hqt
  have far := x.restrict hpq.le hqt le_rfl
  have rel : X q ≠ 0 := by
    rcases split with ⟨nn,pos⟩|⟨nn,pos⟩
    · have h := bridge_positive hpq near (hl.inf hr) nn pos
      rw [captured] at h;exact h.ne'
    · have h := bridge_positive hpq near.reflect (hr.neg.inf hl.neg) nn pos
      change -X p < -X q at h
      rw [captured,neg_zero] at h;exact (neg_pos.mp h).ne
  have d := bridge_displacement hpq.le near hv
  rw [captured,sub_zero] at d
  have h := outgoing_modulus hqt far hw outward err rel
  have tri := abs_add_le ((|X T|-|X q|)-(∫ t in q..T,w t)) (|X q|)
  rw [abs_abs,show (|X T|-|X q|)-(∫ t in q..T,w t)+|X q|=|X T|-(∫ t in q..T,w t) by ring] at tri
  linarith

/-- The two residual components may split in either order. This converts their
actual zeros and strict monotonicity directly into the release condition. -/
theorem split_residual_roots {f h c : ℝ → ℝ} {p q : ℝ} (hpq : p<q)
    (hf : StrictMonoOn f (Icc p q)) (hh : StrictMonoOn h (Icc p q))
    (hc : (∀ t ∈ Icc p q,0<c t) ∨ (∀ t ∈ Icc p q,c t<0))
    (roots : (f p=0 ∧ h q=0) ∨ (h p=0 ∧ f q=0)) :
    Bridge (fun t => c t*f t) (fun t => -(c t*h t)) p q := by
  let u := (p+q)/2
  have hu : u∈Ioo p q := ⟨by dsimp [u];linarith,by dsimp [u];linarith⟩
  have uc : u∈Icc p q := ⟨hu.1.le,hu.2.le⟩
  have pc : p∈Icc p q := ⟨le_rfl,hpq.le⟩
  have qc : q∈Icc p q := ⟨hpq.le,le_rfl⟩
  rcases roots with ⟨fp,hq⟩|⟨hp,fq⟩
  · have fs (t) (ht : t∈Icc p q) : 0 ≤ f t := fp ▸ hf.monotoneOn pc ht ht.1
    have hs (t) (ht : t∈Icc p q) : h t ≤ 0 := hq ▸ hh.monotoneOn ht qc ht.2
    have fu : 0 < f u := fp ▸ hf pc uc hu.1
    have hv : h u < 0 := hq ▸ hh uc qc hu.2
    rcases hc with cp|cn
    · left;constructor
      · intro t ht;have ht' := Ioc_subset_Icc_self ht
        exact le_min (mul_nonneg (cp t ht').le (fs t ht')) (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (cp t ht').le (hs t ht')))
      · exact ⟨u,uc,lt_min (mul_pos (cp u uc) fu) (neg_pos.mpr (mul_neg_of_pos_of_neg (cp u uc) hv))⟩
    · right;constructor
      · intro t ht;have ht' := Ioc_subset_Icc_self ht
        simp only [neg_neg]
        exact le_min (mul_nonneg_of_nonpos_of_nonpos (cn t ht').le (hs t ht')) (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (cn t ht').le (fs t ht')))
      · exact ⟨u,uc,by simp only [neg_neg];exact lt_min (mul_pos_of_neg_of_neg (cn u uc) hv) (neg_pos.mpr (mul_neg_of_neg_of_pos (cn u uc) fu))⟩
  · have fs (t) (ht : t∈Icc p q) : f t ≤ 0 := fq ▸ hf.monotoneOn ht qc ht.2
    have hs (t) (ht : t∈Icc p q) : 0 ≤ h t := hp ▸ hh.monotoneOn pc ht ht.1
    have fu : f u < 0 := fq ▸ hf uc qc hu.2
    have hv : 0 < h u := hp ▸ hh pc uc hu.1
    rcases hc with cp|cn
    · right;constructor
      · intro t ht;have ht' := Ioc_subset_Icc_self ht
        simp only [neg_neg]
        exact le_min (mul_nonneg (cp t ht').le (hs t ht')) (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (cp t ht').le (fs t ht')))
      · exact ⟨u,uc,by simp only [neg_neg];exact lt_min (mul_pos (cp u uc) hv) (neg_pos.mpr (mul_neg_of_pos_of_neg (cp u uc) fu))⟩
    · left;constructor
      · intro t ht;have ht' := Ioc_subset_Icc_self ht
        exact le_min (mul_nonneg_of_nonpos_of_nonpos (cn t ht').le (fs t ht')) (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (cn t ht').le (hs t ht')))
      · exact ⟨u,uc,lt_min (mul_pos_of_neg_of_neg (cn u uc) fu) (neg_pos.mpr (mul_neg_of_neg_of_pos (cn u uc) hv))⟩

/-- Convergence of the release-selected terminal modulus at a fixed later time. -/
theorem resonant_release_convergence {l r X : ℕ → ℝ → ℝ} {w : ℝ → ℝ} {p q D : ℕ → ℝ} {s T V : ℝ}
    (hp : Tendsto p atTop (𝓝 s)) (hq : Tendsto q atTop (𝓝 s)) (hd : Tendsto D atTop (𝓝 0))
    (hw : Continuous w) (ord : ∀ n,p n<q n ∧ q n ≤ T)
    (x : ∀ n,Window (l n) (r n) (X n) (p n) T 0) (captured : ∀ n,X n (p n)=0)
    (hl : ∀ n,ContinuousOn (l n) (Icc (p n) (q n))) (hr : ∀ n,ContinuousOn (r n) (Icc (p n) (q n)))
    (split : ∀ n,Bridge (l n) (r n) (p n) (q n))
    (hv : ∀ n,∀ᵐ t ∂volume.restrict (Ioc (p n) (q n)), |l n t| ≤ V ∧ |r n t| ≤ V)
    (outward : ∀ n,∀ᵐ t ∂volume.restrict (Ioc (q n) T), l n t ≤ 0 ∧ 0 ≤ r n t)
    (err : ∀ n,∀ᵐ t ∂volume.restrict (Ioc (q n) T), |-l n t-w t| ≤ D n ∧ |r n t-w t| ≤ D n) :
    Tendsto (fun n => |X n T|) atTop (𝓝 (∫ t in s..T,w t)) := by
  have hv' : Tendsto (fun n => V*(q n-p n)+D n*(T-q n)) atTop (𝓝 0) := by
    simpa using ((hq.sub hp).const_mul V).add (hd.mul (hq.const_sub T))
  have hW := (intervalIntegral.continuous_primitive (μ:=volume) (fun a b => hw.intervalIntegrable a b) T).continuousAt.tendsto.comp hq
  have hw' : Tendsto (fun n => ∫ t in q n..T,w t) atTop (𝓝 (∫ t in s..T,w t)) := by
    simpa only [Function.comp_def,←intervalIntegral.integral_symm T] using hW.neg
  have hz : Tendsto (fun n => |(|X n T|)-(∫ t in q n..T,w t)|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun n => ?_) hv'
    exact resonant_release_bound (ord n).1 (ord n).2 (x n) (captured n) (hl n) (hr n) (split n) (hv n)
      (hw.intervalIntegrable _ _) (outward n) (err n)
  have hdiff : Tendsto (fun n => |X n T|-(∫ t in q n..T,w t)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr;simpa only [Real.dist_eq,sub_zero] using hz
  simpa only [zero_add,sub_add_cancel] using hdiff.add hw'

end CircleReLUFaceStability
