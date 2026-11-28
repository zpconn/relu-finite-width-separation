module
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic

/-! A nonnegative differentiable energy prevents finite-time escape for a
finite-dimensional locally smooth dissipative field. Picard–Lindelöf gives
jointly continuous solutions on seed/time rectangles. Uniqueness glues them. -/
@[expose] public section
noncomputable section
open Set Metric Filter
open scoped NNReal Topology
namespace CircleSmoothExistence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The energy estimate remains valid after multiplying the field by any
spatial scalar between zero and one. -/
theorem cutoff_displacement {F : E → E} {L : E → ℝ} (hL : Differentiable ℝ L)
    (hn : ∀ x, 0 ≤ L x) (hd : ∀ x, fderiv ℝ L x (F x) ≤ -(‖F x‖^2))
    {c : E → ℝ} (hc : ∀ x, c x ∈ Icc 0 1) {p : ℝ → E} {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hp : ∀ u ∈ Icc 0 T, HasDerivWithinAt p (c (p u) • F (p u)) (Icc 0 T) u) :
    ‖p t - p 0‖ ≤ t + L (p 0) := by
  obtain ⟨g,hg,ge⟩ := exists_dual_vector'' ℝ (p t - p 0)
  change g (p t - p 0) = ‖p t - p 0‖ at ge
  let H := fun u => g (p u) + L (p u) - u
  let V := fun u => c (p u) • F (p u)
  let dH := fun u => g (V u) + fderiv ℝ L (p u) (V u) - 1
  have d : ∀ u ∈ Icc 0 T, HasDerivWithinAt H (dH u) (Icc 0 T) u := by
    intro u hu
    exact ((g.hasFDerivAt.comp_hasDerivWithinAt u (hp u hu)).add
      ((hL (p u)).hasFDerivAt.comp_hasDerivWithinAt u (hp u hu))).sub
      (hasDerivWithinAt_id _ _)
  have dn : ∀ u, dH u ≤ 0 := by
    intro u
    have h1 : g (F (p u)) ≤ ‖F (p u)‖ := (le_abs_self _).trans <|
      (g.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hg (norm_nonneg (F (p u))))
    have h2 : g (F (p u)) + fderiv ℝ L (p u) (F (p u)) ≤ 1 := by
      nlinarith [hd (p u), sq_nonneg (‖F (p u)‖ - 1/2)]
    dsimp [dH,V]
    simp only [map_smul, smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h2 (hc (p u)).1, (hc (p u)).2]
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0:ℝ) T)
    (HasDerivWithinAt.continuousOn d)
    (fun u hu => (d u (interior_subset hu)).mono interior_subset) (fun u _ => dn u)
  have h := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  dsimp [H] at h
  rw [← ge, map_sub]
  linarith [hn (p t)]

/-- A classical solution on a closed time interval, including one-sided
derivatives at the endpoints. -/
def Segment (F : E → E) (x : E) (T : ℝ) (p : ℝ → E) : Prop :=
  p 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt p (F (p t)) (Icc 0 T) t

variable [FiniteDimensional ℝ E]

theorem rectangle {F : E → E} (hF : ContDiff ℝ 1 F) {L : E → ℝ}
    (hL : Differentiable ℝ L) (hn : ∀ x, 0 ≤ L x)
    (hd : ∀ x, fderiv ℝ L x (F x) ≤ -(‖F x‖^2)) (r : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : E × ℝ → E, (∀ x ∈ closedBall 0 (r:ℝ), Segment F x T (fun t => P (x,t))) ∧
      ContinuousOn P (closedBall 0 (r:ℝ) ×ˢ Icc 0 T) := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) (r:ℝ)).exists_bound_of_continuousOn
      hL.continuous.continuousOn
  let R := (r:ℝ) + T + |B| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let c : ContDiffBump (0:E) := ⟨R,R+1,hR,by linarith⟩
  let G := fun x => c x • F x
  have hs : ContDiff ℝ 1 G := c.contDiff.smul hF
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) (R+1)).exists_bound_of_continuousOn
      hs.continuous.continuousOn
  let b := Real.toNNReal M
  have bound : ∀ x, ‖G x‖ ≤ b := by
    intro x
    by_cases hx : x ∈ closedBall (0:E) (R+1)
    · exact (hM _ hx).trans (Real.le_coe_toNNReal _)
    · have hz : c x = 0 := c.zero_of_le_dist (by
        change R+1 ≤ dist x 0
        exact le_of_lt (lt_of_not_ge hx))
      simp [G,hz]
  let a := r + b * T.toNNReal
  obtain ⟨K,hK⟩ := hs.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 (a:ℝ))
      (isCompact_closedBall 0 _)
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
  have pl : IsPicardLindelof (fun _ : ℝ => G) t₀ 0 a r b K := {
    lipschitzOnWith := fun _ _ => hK
    continuousOn := fun _ _ => continuousOn_const
    norm_le := fun _ _ x _ => bound x
    mul_max_le := by simp [t₀,a,Real.toNNReal_of_nonneg hT, max_eq_left hT] }
  obtain ⟨P,hP,hPc⟩ := pl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨P,?_,hPc⟩
  intro x hx
  obtain ⟨init,path⟩ := hP x hx
  change P (x,0) = x at init
  refine ⟨init,fun t ht => ?_⟩
  have move := cutoff_displacement hL hn hd (c:=c) (fun _ => ⟨c.nonneg,c.le_one⟩)
    (p:=fun u => P (x,u)) ht path
  rw [init] at move
  have xbound : ‖x‖ ≤ r := by simpa using hx
  have lossbound : L x ≤ |B| :=
    (le_abs_self _).trans ((hB x hx).trans (le_abs_self _))
  have zbound : P (x,t) ∈ closedBall (0:E) c.rIn := by
    rw [mem_closedBall, dist_zero_right]
    change ‖P (x,t)‖ ≤ R
    have tri := norm_add_le (P (x,t)-x) x
    rw [sub_add_cancel] at tri
    dsimp [R]
    linarith [ht.2]
  simpa [G,c.one_of_mem_closedBall zbound] using path t ht

omit [FiniteDimensional ℝ E] in
theorem Segment.restrict {F : E → E} {x : E} {t T : ℝ} {p : ℝ → E}
    (hp : Segment F x T p) (ht : t ≤ T) : Segment F x t p :=
  ⟨hp.1, fun _ hu => (hp.2 _ (Icc_subset_Icc_right ht hu)).mono (Icc_subset_Icc_right ht)⟩

omit [FiniteDimensional ℝ E] in
theorem Segment.unique {F : E → E} (hF : ContDiff ℝ 1 F) {x : E} {T : ℝ} {p q : ℝ → E}
    (hp : Segment F x T p) (hq : Segment F x T q) : EqOn p q (Icc 0 T) := by
  have pc := HasDerivWithinAt.continuousOn hp.2
  have qc := HasDerivWithinAt.continuousOn hq.2
  let S := p '' Icc 0 T ∪ q '' Icc 0 T
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s:=S) ((isCompact_Icc.image_of_continuousOn pc).union (isCompact_Icc.image_of_continuousOn qc))
    (hF.locallyLipschitz.locallyLipschitzOn)
  apply ODE_solution_unique_of_mem_Icc_right (v:=fun _ => F) (s:=fun _ => S) (fun _ _ => hK) pc
    (fun t ht => (hp.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) qc
    (fun t ht => (hq.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) (hp.1.trans hq.1.symm)

/-- Canonical evaluation, extended to negative time at the initial state. -/
def flow (F : E → E) (x : E) (t : ℝ) : E := by
  classical
  exact if h : ∃ p, Segment F x (max t 0) p then h.choose (max t 0) else x

omit [FiniteDimensional ℝ E] in
theorem flow_eq {F : E → E} (hF : ContDiff ℝ 1 F) {x : E} {T t : ℝ} {p : ℝ → E}
    (hp : Segment F x T p) (ht : max t 0 ≤ T) : flow F x t = p (max t 0) := by
  have hor := hp.restrict ht
  have h : ∃ p, Segment F x (max t 0) p := ⟨p,hor⟩
  rw [flow,dite_eq_left h]
  exact h.choose_spec.unique hF hor ⟨le_max_right _ _,le_rfl⟩

theorem continuous_flow {F : E → E} (hF : ContDiff ℝ 1 F) {L : E → ℝ}
    (hL : Differentiable ℝ L) (hn : ∀ x, 0 ≤ L x)
    (hd : ∀ x, fderiv ℝ L x (F x) ≤ -(‖F x‖^2)) :
    Continuous (fun a : E × ℝ => flow F a.1 a.2) := by
  rw [continuous_iff_continuousAt]
  intro a
  let r := ‖a.1‖₊ + 1
  let T := max a.2 0 + 1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨P,hP,pc⟩ := rectangle hF hL hn hd r hT
  let g := fun u : E × ℝ => (u.1, max u.2 0)
  have gc : Continuous g := continuous_fst.prodMk (continuous_snd.max continuous_const)
  have ax : a.1 ∈ ball (0:E) (r:ℝ) := by simp [r]
  have hX : ∀ᶠ u in 𝓝 a, u.1 ∈ closedBall (0:E) (r:ℝ) :=
    Filter.Eventually.mono (continuous_fst.continuousAt (isOpen_ball.mem_nhds ax)) fun _ hu => ball_subset_closedBall hu
  have htime : ∀ᶠ u in 𝓝 a, max u.2 0 ≤ T := by
    have hlt : max a.2 0 < T := by dsimp [T]; linarith
    exact Filter.Eventually.mono ((continuous_snd.max continuous_const).continuousAt (Iio_mem_nhds hlt))
      fun _ ht => le_of_lt ht
  have hmem : ∀ᶠ u in 𝓝 a, g u ∈ closedBall (0:E) (r:ℝ) ×ˢ Icc 0 T := by
    filter_upwards [hX,htime] with u hu ht
    exact ⟨hu,le_max_right _ _,ht⟩
  have tnd := (pc (g a) hmem.self_of_nhds).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨gc.continuousAt,hmem⟩)
  have eq : (fun u : E × ℝ => flow F u.1 u.2) =ᶠ[𝓝 a] (P ∘ g) := by
    filter_upwards [hX,htime] with u hu ht
    exact flow_eq hF (hP _ hu) ht
  change Tendsto _ _ (𝓝 (flow F a.1 a.2))
  rw [show flow F a.1 a.2 = P (g a) from eq.self_of_nhds]
  exact tnd.congr' eq.symm

theorem flow_segment {F : E → E} (hF : ContDiff ℝ 1 F) {L : E → ℝ}
    (hL : Differentiable ℝ L) (hn : ∀ x, 0 ≤ L x)
    (hd : ∀ x, fderiv ℝ L x (F x) ≤ -(‖F x‖^2)) (x : E) {T : ℝ} (hT : 0 ≤ T) :
    Segment F x T (flow F x) := by
  obtain ⟨P,hP,_⟩ := rectangle hF hL hn hd ‖x‖₊ hT
  have hp := hP x (by simp)
  have eq : EqOn (flow F x) (fun t => P (x,t)) (Icc 0 T) := by
    intro t ht
    simpa only [max_eq_left ht.1] using flow_eq (t:=t) hF hp (max_le ht.2 hT)
  refine ⟨(eq (left_mem_Icc.mpr hT)).trans hp.1,fun t ht => ?_⟩
  rw [eq ht]
  exact (hp.2 t ht).congr (fun _ hu => eq hu) (eq ht)

omit [FiniteDimensional ℝ E] in
/-- Selecting a countable collection of flows by a measurable initial mask
preserves measurability, including seeds on mask boundaries. -/
theorem measurable_select {M Ω : Type*} [MeasurableSpace M] [Countable M] [MeasurableSingletonClass M]
    [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    {idx : Ω → M} (hm : Measurable idx) {init : Ω → E} (hx : Measurable init)
    {time : Ω → ℝ} (ht : Measurable time) {F : M → E → E}
    (hc : ∀ i, Continuous (fun a : E × ℝ => flow (F i) a.1 a.2)) :
    Measurable (fun ω => flow (F (idx ω)) (init ω) (time ω)) := by
  have hall : Measurable (fun z : M × (E × ℝ) => flow (F z.1) z.2.1 z.2.2) :=
    measurable_from_prod_countable_right fun i => (hc i).measurable
  exact hall.comp (hm.prodMk (hx.prodMk ht))

omit [FiniteDimensional ℝ E] in
theorem Segment.lipschitz {F : E → E} (hF : Continuous F) {x : E} {T : ℝ} {p : ℝ → E}
    (hp : Segment F x T p) : ∃ K, LipschitzOnWith K p (Icc 0 T) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.comp_continuousOn (HasDerivWithinAt.continuousOn hp.2))
  exact ⟨M.toNNReal,(convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hp.2
    (fun u hu => NNReal.coe_le_coe.mp ((hM u hu).trans (Real.le_coe_toNNReal _)))⟩

/-- Tangent-line extension makes zero an ambient differentiability point. The
positive-time trajectory agrees exactly with the global physical solution. -/
def trajectory (F : E → E) (x : E) (t : ℝ) := if 0≤t then flow F x t else x + t • F x

omit [FiniteDimensional ℝ E] in
theorem trajectory_regular {F : E → E} {x : E} (h : ∀ T, 0≤T → Segment F x T (flow F x))
    {t : ℝ} (ht : 0≤t) : HasDerivAt (trajectory F x) (F (trajectory F x t)) t := by
  have right : ∀ u ∈ Ici (0:ℝ), trajectory F x u = flow F x u := fun u hu => ite_eq_left hu
  rw [right t ht]
  have hp := h (t+1) (by linarith)
  rcases ht.eq_or_lt with hz|hz
  · subst t
    rw [hp.1]
    have d := (hp.2 0 (by simp)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num : (0:ℝ)<0+1))
    rw [hp.1] at d
    have dr := d.congr right (right _ le_rfl)
    have left : ∀ u ∈ Iic (0:ℝ), trajectory F x u = x + u • F x := by
      intro u hu
      rcases hu.eq_or_lt with rfl|hl
      · simp [trajectory,hp.1]
      · exact ite_eq_right (not_le_of_gt hl)
    have dl := (((hasDerivAt_id (0:ℝ)).smul_const (F x)).const_add x).hasDerivWithinAt (s:=Iic (0:ℝ))
    have dl' : HasDerivWithinAt (trajectory F x) (F x) (Iic (0:ℝ)) 0 := by
      simpa using dl.congr left (left _ le_rfl)
    simpa only [Ici_union_Iic,hasDerivWithinAt_univ] using dr.union dl'
  · have hder := (hp.2 t ⟨ht,by linarith⟩).hasDerivAt (Icc_mem_nhds hz (by linarith))
    exact (Filter.EventuallyEq.hasDerivAt_iff
      (Filter.Eventually.mono (Ici_mem_nhds hz) right)).2 hder

theorem trajectory_continuous {F : E → E} (hF : ContDiff ℝ 1 F) {L : E → ℝ}
    (hL : Differentiable ℝ L) (hn : ∀ x, 0 ≤ L x) (hd : ∀ x, fderiv ℝ L x (F x) ≤ -(‖F x‖^2)) :
    Continuous (fun a : E × ℝ => trajectory F a.1 a.2) := by
  apply (continuous_flow hF hL hn hd).if_le
    (continuous_fst.add (continuous_snd.smul (hF.continuous.comp continuous_fst)))
    continuous_const continuous_snd
  intro a ha
  change 0=a.2 at ha
  change flow F a.1 a.2 = a.1 + a.2 • F a.1
  rw [←ha,zero_smul,add_zero]
  exact (flow_segment hF hL hn hd a.1 (T:=0) le_rfl).1

end CircleSmoothExistence
