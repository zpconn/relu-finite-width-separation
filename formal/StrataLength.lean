module
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! A finite list of critical loss levels gives an integrable inverse-power weight.
It may be infinite at those levels: the one-dimensional area formula accounts
also for times when a decreasing absolutely continuous loss pauses there. -/
public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal
namespace CircleStrataLength

def density (C : Finset ℝ) (q x : ℝ) : ℝ := ∑ c ∈ C, |x-c| ^ (-q)

def weight (C : Finset ℝ) (q x : ℝ) : ℝ≥0∞ :=
  if x ∈ C then ⊤ else ENNReal.ofReal (density C q x)

theorem density_nonneg (C : Finset ℝ) (q x : ℝ) : 0 ≤ density C q x :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem shifted_integrable {q : ℝ} (hq : q<1) (c a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x-c| ^ (-q)) volume a b := by
  let f := fun x : ℝ => |x| ^ (-q)
  have hl : LocallyIntegrable f volume := by
    apply locallyIntegrable_of_norm_le_rpow (C:=1) (α:=q) (by simp) (by simpa)
    · exact ae_of_all _ fun x => by
        simp only [f,Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),one_mul]
        exact le_rfl
    · exact ((continuous_abs.measurable).pow_const (-q)).aestronglyMeasurable
  have hi : IntervalIntegrable f volume (a-c) (b-c) :=
    (intervalIntegrable_iff').2 (hl.integrableOn_isCompact isCompact_uIcc)
  simpa only [sub_add_cancel] using hi.comp_sub_right c

theorem density_integrable (C : Finset ℝ) {q : ℝ} (hq : q<1) (a b : ℝ) :
    IntegrableOn (density C q) (Icc a b) := by
  apply integrable_finsetSum
  intro c _
  exact ((intervalIntegrable_iff').1 (shifted_integrable hq c a b)).mono_set Icc_subset_uIcc

theorem weight_integral (C : Finset ℝ) {q : ℝ} (hq : q<1) (a b : ℝ) :
    ∫⁻ x in Icc a b, weight C q x = ENNReal.ofReal (∫ x in Icc a b, density C q x) := by
  rw [ofReal_integral_eq_lintegral_ofReal (density_integrable C hq a b)
    (ae_of_all _ (density_nonneg C q))]
  apply lintegral_congr_ae
  filter_upwards [C.finite_toSet.countable.ae_notMem (volume.restrict (Icc a b))] with x hx
  exact ite_eq_right hx

theorem speed_le_weight {C : Finset ℝ} {q x M v D : ℝ} (hM : 0<M) (hv : 0≤v)
    (hD : v^2≤D) (hlevel : ∃ c∈C, |x-c|^q ≤ M*v) :
    ENNReal.ofReal v ≤ ENNReal.ofReal M * (ENNReal.ofReal D * weight C q x) := by
  by_cases vz : v=0
  · simp [vz]
  have dp : 0<D := (sq_pos_of_ne_zero vz).trans_le hD
  by_cases crit : x∈C
  · simp [weight,crit,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr dp),
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hM)]
  obtain ⟨c,hc,hg⟩ := hlevel
  have dx : 0 < |x-c| := abs_pos.mpr (sub_ne_zero.mpr (fun e => crit (e ▸ hc)))
  have pp := Real.rpow_pos_of_pos dx q
  have one : v ≤ M*(D* |x-c|^(-q)) := by
    rw [Real.rpow_neg dx.le]
    rw [show M*(D*(|x-c|^q)⁻¹) = M*D/(|x-c|^q) by ring]
    apply (le_div_iff₀ pp).2
    nlinarith only [mul_le_mul_of_nonneg_left hg hv, mul_le_mul_of_nonneg_left hD hM.le]
  have hs : |x-c|^(-q) ≤ density C q x :=
    Finset.single_le_sum (fun i _ => Real.rpow_nonneg (abs_nonneg (x-i)) (-q)) hc
  have h := ENNReal.ofReal_le_ofReal (one.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs dp.le) hM.le))
  simpa only [weight,ite_eq_right crit, ENNReal.ofReal_mul hM.le,ENNReal.ofReal_mul dp.le] using h

theorem loss_antitone {a b : ℝ} (hab : a≤b) {L D : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval L a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt L (-D t) t ∧ 0≤D t) :
    AntitoneOn L (Icc a b) := by
  intro u hu w hw huw
  have ac := hac.mono (by
    rw [uIcc_of_le huw, uIcc_of_le hab]
    exact Icc_subset_Icc hu.1 hw.2)
  have h := ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le huw] at h
  have hdu := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hu.1 hw.2) le_rfl) hd
  have hi : (∫ t in Ioc u w, deriv L t) ≤ 0 := integral_nonpos_of_ae (by
    filter_upwards [hdu] with t ht
    rw [ht.1.deriv]; exact neg_nonpos_of_nonneg ht.2)
  linarith

/-- Area bound on a full-measure differentiability set. The extended-real
density may be infinite on a null subset of the loss axis. -/
theorem area_bound {a b lo hi : ℝ} {L v D : ℝ → ℝ} (u : ℝ → ℝ≥0∞)
    (hab : a≤b) (hac : AbsolutelyContinuousOnInterval L a b) (hl : lo≤L b) (hu : L a≤hi)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt L (-D t) t ∧ 0≤D t ∧
      ENNReal.ofReal (v t) ≤ ENNReal.ofReal (D t)*u (L t)) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal (v t)) ≤ ∫⁻ x in Icc lo hi, u x := by
  have hm := loss_antitone hab hac (hd.mono (fun _ h => ⟨h.1,h.2.1⟩))
  obtain ⟨s,hs,hs_meas,good⟩ := hd.exists_measurable_mem
  let E := Ioc a b ∩ s
  have hE : MeasurableSet E := measurableSet_Ioc.inter hs_meas
  have heq : E =ᵐ[volume] Ioc a b := by
    have hall := (ae_restrict_iff' measurableSet_Ioc).1 (show ∀ᵐ t ∂volume.restrict (Ioc a b), t∈s from hs)
    filter_upwards [hall] with t ht
    exact propext ⟨fun h => h.1, fun h => ⟨h,ht h⟩⟩
  have hsub : E ⊆ Icc a b := fun _ h => ⟨h.1.1.le,h.1.2⟩
  have img : L '' E ⊆ Icc lo hi := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨hl.trans (hm (hsub ht) ⟨hab,le_rfl⟩ (hsub ht).2),
      (hm ⟨le_rfl,hab⟩ (hsub ht) (hsub ht).1).trans hu⟩
  have changeVar := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn hE
    (fun t ht => (good t ht.2).1.hasDerivWithinAt) (hm.mono hsub) u
  simp only [neg_neg] at changeVar
  rw [← Measure.restrict_congr_set heq]
  apply le_trans (b:=∫⁻ t in E, ENNReal.ofReal (D t)*u (L t))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hE] with t ht
    exact (good t ht.2).2.2
  · rw [← changeVar]
    exact lintegral_mono_set img

/-- All constants on the right depend only on the fixed range of the loss,
its finite critical-level list, its exponent and the gradient inequality. -/
theorem path_length_lintegral {a b lo hi q M : ℝ} {L v D : ℝ → ℝ} (C : Finset ℝ)
    (hab : a≤b) (hq : q<1) (hM : 0<M) (hac : AbsolutelyContinuousOnInterval L a b)
    (hl : lo≤L b) (hu : L a≤hi)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt L (-D t) t ∧ 0≤v t ∧
      v t^2≤D t ∧ ∃ c∈C, |L t-c|^q ≤ M*v t) :
    ∫⁻ t in Ioc a b, ENNReal.ofReal (v t) ≤
      ENNReal.ofReal M * ENNReal.ofReal (∫ x in Icc lo hi, density C q x) := by
  rw [← weight_integral C hq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply area_bound _ hab hac hl hu
  filter_upwards [hd] with t ht
  refine ⟨ht.1,(sq_nonneg _).trans ht.2.2.1,?_⟩
  simpa only [mul_left_comm] using speed_le_weight hM ht.2.1 ht.2.2.1 ht.2.2.2

/-- The singular mass in a unit neighborhood of a critical level is independent of the level. -/
theorem unit_mass {q : ℝ} (hq : q<1) (c : ℝ) :
    ∫ x in Icc (c-1) (c+1), |x-c|^(-q) = 2/(1-q) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : c-1≤c+1)]
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => |x|^(-q)) c]
  rw [show c-1-c = -1 by ring, show c+1-c=1 by ring]
  have hi (u w : ℝ) : IntervalIntegrable (fun x : ℝ => |x|^(-q)) volume u w := by
    simpa using shifted_integrable hq 0 u w
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1)]
  have symm : (∫ x in (-1:ℝ)..0, |x|^(-q)) = ∫ x in (0:ℝ)..1, |x|^(-q) := by
    simpa using (intervalIntegral.integral_comp_neg (a:=0) (b:=1) (fun x : ℝ => |x|^(-q))).symm
  have pos : (∫ x in (0:ℝ)..1, |x|^(-q)) = ∫ x in (0:ℝ)..1, x^(-q) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx; simp only [abs_of_pos hx.1]
  rw [symm,pos,integral_rpow (Or.inl (show -1 < -q by linarith))]
  rw [one_rpow,zero_rpow (by linarith : -q+1 ≠ 0),sub_zero]
  ring

theorem pole_mass_le {q lo hi : ℝ} (hq₀ : 0≤q) (hq : q<1) (hh : lo≤hi) (c : ℝ) :
    (∫ x in Icc lo hi, |x-c|^(-q)) ≤ hi-lo + 2/(1-q) := by
  let p := fun x : ℝ => |x-c|^(-q)
  let near := (Icc (c-1) (c+1)).indicator p
  have hp (u w : ℝ) : IntegrableOn p (Icc u w) :=
    ((intervalIntegrable_iff').1 (shifted_integrable hq c u w)).mono_set Icc_subset_uIcc
  have hn : Integrable near := (integrable_indicator_iff measurableSet_Icc).2 (hp _ _)
  have nn (x : ℝ) : 0 ≤ near x := by
    apply Set.indicator_nonneg; intro y _; exact rpow_nonneg (abs_nonneg _) _
  have dom (x : ℝ) : p x ≤ 1 + near x := by
    by_cases h : x∈Icc (c-1) (c+1)
    · simp [near,Set.indicator_of_mem h]
    · have hd : 1 ≤ |x-c| := by
        by_contra! hc; obtain ⟨h1,h2⟩ := abs_lt.mp hc
        exact h ⟨by linarith,by linarith⟩
      simpa [near,Set.indicator_of_notMem h] using Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith : -q≤0)
  calc
    _ ≤ ∫ x in Icc lo hi, 1 + near x := integral_mono (hp lo hi) (integrable_const 1 |>.add hn.integrableOn) dom
    _ = (hi-lo) + ∫ x in Icc lo hi, near x := by
      rw [integral_add (integrable_const 1) hn.integrableOn]
      simp [hh]
    _ ≤ (hi-lo) + ∫ x, near x := by
      exact add_le_add_right (integral_mono_measure Measure.restrict_le_self (ae_of_all _ nn) hn) _
    _ = _ := by rw [show (∫ x, near x)=_ from integral_indicator measurableSet_Icc,unit_mass hq]

theorem density_mass_le (C : Finset ℝ) {q lo hi : ℝ} (hq₀ : 0≤q) (hq : q<1) (hh : lo≤hi) :
    (∫ x in Icc lo hi, density C q x) ≤ C.card*(hi-lo+2/(1-q)) := by
  unfold density
  rw [integral_finsetSum]
  · simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s:=C) (fun c _ => pole_mass_le hq₀ hq hh c)
  · intro c _
    exact ((intervalIntegrable_iff').1 (shifted_integrable hq c lo hi)).mono_set Icc_subset_uIcc

/-- The total speed is integrable and its bound is linear in the loss range, uniformly in time. -/
theorem path_length {a b lo hi q M : ℝ} {L v D : ℝ → ℝ} (C : Finset ℝ)
    (hab : a≤b) (hq₀ : 0≤q) (hq : q<1) (hM : 0<M) (hac : AbsolutelyContinuousOnInterval L a b)
    (hl : lo≤L b) (hu : L a≤hi) (hv : AEStronglyMeasurable v (volume.restrict (Ioc a b)))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt L (-D t) t ∧ 0≤v t ∧
      v t^2≤D t ∧ ∃ c∈C, |L t-c|^q ≤ M*v t) :
    IntegrableOn v (Ioc a b) ∧ (∫ t in Ioc a b, v t) ≤ M*(C.card*(hi-lo+2/(1-q))) := by
  have h := path_length_lintegral C hab hq hM hac hl hu hd
  rw [← ENNReal.ofReal_mul hM.le] at h
  have nn := hd.mono (fun _ hh => hh.2.1)
  have hin := (lintegral_ofReal_ne_top_iff_integrable hv nn).1 ((lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne)
  have hm := loss_antitone hab hac (hd.mono (fun t hh => ⟨hh.1,(sq_nonneg (v t)).trans hh.2.2.1⟩))
  have hr := hl.trans ((hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab).trans hu)
  have mass := density_mass_le C hq₀ hq hr
  rw [← ofReal_integral_eq_lintegral_ofReal hin nn] at h
  have hp := mul_nonneg hM.le (integral_nonneg (density_nonneg C q) (μ:=volume.restrict (Icc lo hi)))
  exact ⟨hin,((ENNReal.ofReal_le_ofReal_iff hp).1 h).trans (mul_le_mul_of_nonneg_left mass hM.le)⟩

theorem level_witness {C : Finset ℝ} (hne : C.Nonempty) {q x z : ℝ}
    (h : Metric.infDist x (C : Set ℝ) ^ q ≤ z) : ∃ c ∈ C, |x-c| ^ q ≤ z := by
  obtain ⟨c,hc,he⟩ := C.finite_toSet.isClosed.exists_infDist_eq_dist hne x
  exact ⟨c,hc,by simpa [he,Real.dist_eq] using h⟩

/-- An absolutely continuous parameter curve moves at most its integrated speed. -/
theorem displacement_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X V : ℝ → E} {v : ℝ → ℝ} {a b : ℝ} (hab : a≤b) (hX : AbsolutelyContinuousOnInterval X a b)
    (hv : IntegrableOn v (Ioc a b))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt X (V t) t ∧ ‖V t‖≤v t) :
    ‖X b - X a‖ ≤ ∫ t in Ioc a b, v t := by
  obtain ⟨g,hg,ge⟩ := exists_dual_vector'' ℝ (X b-X a)
  have ac := g.lipschitzWith.lipschitzOnWith.comp_absolutelyContinuousOnInterval
    (show MapsTo X (uIcc a b) univ from fun _ _ => trivial) hX
  have ft := ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab] at ft
  change g (X b-X a) = ‖X b-X a‖ at ge
  simp only [Function.comp_apply] at ft
  rw [← ge,map_sub,← ft]
  apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 ac.intervalIntegrable_deriv) hv
  filter_upwards [hd] with t ht
  have dg : HasDerivAt (g ∘ X) (g (V t)) t := g.hasFDerivAt.comp_hasDerivAt t ht.1
  rw [dg.deriv]
  have hmul : ‖g‖*‖V t‖ ≤ ‖V t‖ := by
    simpa using mul_le_mul_of_nonneg_right hg (norm_nonneg (V t))
  exact (le_abs_self _).trans ((g.le_opNorm _).trans (hmul.trans ht.2))

/-- Uniform finite-interval length estimates imply the same estimate on the half-line. -/
theorem total_of_parts {a K : ℝ} {v : ℝ → ℝ} (nn : 0 ≤ᵐ[volume.restrict (Ioi a)] v)
    (part : ∀ b, a≤b → IntegrableOn v (Ioc a b) ∧ (∫ t in Ioc a b, v t) ≤ K) :
    IntegrableOn v (Ioi a) ∧ (∫ t in Ioi a, v t) ≤ K := by
  have hin : IntegrableOn v (Ioi a) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b:=id) K a ?_ tendsto_id ?_
    · intro b
      by_cases h : a≤b
      · exact (part b h).1
      · simp [Ioc_eq_empty_of_le (le_of_not_ge h)]
    · filter_upwards [eventually_ge_atTop a] with b hb
      rw [id_eq,intervalIntegral.integral_of_le hb]
      have heq : (fun x => ‖v x‖) =ᵐ[volume.restrict (Ioc a b)] v :=
        (ae_restrict_of_ae_restrict_of_subset (fun _ h => h.1) nn).mono (fun _ ht => abs_of_nonneg ht)
      rw [integral_congr_ae heq]
      exact (part b hb).2
  refine ⟨hin,le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a hin (b:=id) tendsto_id) ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hb
  simpa only [id_eq,intervalIntegral.integral_of_le hb] using (part b hb).2

/-- The same polynomial estimate holds for the entire half-line. -/
theorem total_length {a lo hi q M : ℝ} {L v D : ℝ → ℝ} (C : Finset ℝ)
    (hq₀ : 0≤q) (hq : q<1) (hM : 0<M)
    (hac : ∀ b, a≤b → AbsolutelyContinuousOnInterval L a b)
    (hl : ∀ t, a≤t → lo≤L t) (hu : L a≤hi)
    (hv : AEStronglyMeasurable v (volume.restrict (Ioi a)))
    (hd : ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt L (-D t) t ∧ 0≤v t ∧
      v t^2≤D t ∧ ∃ c∈C, |L t-c|^q ≤ M*v t) :
    IntegrableOn v (Ioi a) ∧ (∫ t in Ioi a, v t) ≤ M*(C.card*(hi-lo+2/(1-q))) := by
  let K := M*(C.card*(hi-lo+2/(1-q)))
  have sub (b : ℝ) : Ioc a b ⊆ Ioi a := fun _ h => h.1
  have part (b : ℝ) (h : a≤b) : IntegrableOn v (Ioc a b) ∧ (∫ t in Ioc a b, v t) ≤ K :=
    path_length C h hq₀ hq hM (hac b h) (hl b h) hu
      (hv.mono_measure (Measure.restrict_mono (sub b) le_rfl)) (ae_restrict_of_ae_restrict_of_subset (sub b) hd)
  exact total_of_parts (hd.mono (fun _ h => h.2.1)) part

/-- Integrable speed on the half-line gives a genuine endpoint of the full
continuous-time curve; its displacement is at most the total length. -/
theorem endpoint_of_speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X V : ℝ → E} {v : ℝ → ℝ} {a : ℝ} (hX : ∀ b, a≤b → AbsolutelyContinuousOnInterval X a b)
    (hv : IntegrableOn v (Ioi a))
    (hd : ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt X (V t) t ∧ ‖V t‖≤v t) :
    ∃ e, Tendsto X atTop (nhds e) ∧ ‖e-X a‖ ≤ ∫ t in Ioi a, v t := by
  have nn := hd.mono (fun t ht => (norm_nonneg (V t)).trans ht.2)
  have tail {K u w : ℝ} (ha : a≤K) (hu : K≤u) (hw : u≤w) :
      ‖X w-X u‖ ≤ ∫ t in Ioi K, v t := by
    have sub : Ioc u w ⊆ Ioi K := fun _ h => hu.trans_lt h.1
    have sub' := sub.trans (Ioi_subset_Ioi ha)
    have ac := (hX w (ha.trans (hu.trans hw))).mono (by
      rw [uIcc_of_le hw, uIcc_of_le (ha.trans (hu.trans hw))]
      exact Icc_subset_Icc_left (ha.trans hu))
    apply (displacement_le hw ac (hv.mono_set sub') (ae_restrict_of_ae_restrict_of_subset sub' hd)).trans
    exact setIntegral_mono_set (hv.mono_set (Ioi_subset_Ioi ha))
      (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ha) nn) (ae_of_all _ sub)
  have hzero := tendsto_integral_Ioi_zero (μ:=volume) (f:=v) (b:=id) tendsto_id
  have ca : CauchySeq X := by
    apply Metric.cauchySeq_iff.2
    intro ε he
    obtain ⟨K,hK⟩ := eventually_atTop.1 ((eventually_ge_atTop a).and (hzero.eventually_lt_const he))
    have h := hK K le_rfl
    refine ⟨K,fun u hu w hw => ?_⟩
    rcases le_total u w with h' | h'
    · rw [dist_comm,dist_eq_norm]
      exact (tail h.1 hu h').trans_lt h.2
    · rw [dist_eq_norm]; exact (tail h.1 hw h').trans_lt h.2
  obtain ⟨e,he⟩ := cauchySeq_tendsto_of_complete ca
  refine ⟨e,he,le_of_tendsto ((he.sub_const _).norm) ?_⟩
  exact (eventually_ge_atTop a).mono fun _ h => tail le_rfl le_rfl h

/-- It suffices to know the level inequality only at small positive speeds.
At larger speeds, energy pays at most the loss drop divided by the cutoff. -/
theorem small_speed_length {a b lo hi q M δ : ℝ} {L v D : ℝ → ℝ} (C : Finset ℝ)
    (hab : a≤b) (hq₀ : 0≤q) (hq : q<1) (hM : 0<M) (hδ : 0<δ)
    (hac : AbsolutelyContinuousOnInterval L a b) (hl : lo≤L b) (hu : L a≤hi)
    (hv : AEStronglyMeasurable v (volume.restrict (Ioc a b)))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt L (-D t) t ∧ 0≤v t ∧ v t^2≤D t ∧
      (0<v t → v t≤δ → ∃ c∈C, |L t-c|^q ≤ M*v t)) :
    IntegrableOn v (Ioc a b) ∧ (∫ t in Ioc a b, v t) ≤
      (hi-lo)/δ + M*(C.card*(hi-lo+2/(1-q))) := by
  let u := fun x => ENNReal.ofReal (1/δ) + ENNReal.ofReal M * weight C q x
  have hm := loss_antitone hab hac (hd.mono (fun t h => ⟨h.1,(sq_nonneg (v t)).trans h.2.2.1⟩))
  have hr := hl.trans ((hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab).trans hu)
  have nn := hd.mono (fun _ h => h.2.1)
  have h := area_bound u hab hac hl hu (v:=v) (D:=D) (by
    filter_upwards [hd] with t ht
    obtain ⟨der,vn,vs,wit⟩ := ht
    have dn := (sq_nonneg _).trans vs
    refine ⟨der,dn,?_⟩
    by_cases vz : v t=0
    · simp [vz]
    rw [show ENNReal.ofReal (D t)*u (L t) = ENNReal.ofReal (D t)*ENNReal.ofReal (1/δ) +
      ENNReal.ofReal M*(ENNReal.ofReal (D t)*weight C q (L t)) by dsimp [u]; ring]
    by_cases small : v t≤δ
    · exact (speed_le_weight hM vn vs (wit (lt_of_le_of_ne vn (Ne.symm vz)) small)).trans (le_add_self)
    · apply le_trans _ (le_self_add)
      rw [← ENNReal.ofReal_mul dn]
      apply ENNReal.ofReal_le_ofReal
      rw [show D t*(1/δ) = D t/δ by ring, le_div_iff₀ hδ]
      exact (mul_le_mul_of_nonneg_left (le_of_not_ge small) vn).trans (by simpa [sq] using vs))
  dsimp only [u] at h
  rw [lintegral_add_left (measurable_const),lintegral_const,Measure.restrict_apply_univ,
    Real.volume_Icc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,weight_integral C hq,
    ← ENNReal.ofReal_mul (by positivity : 0≤1/δ),← ENNReal.ofReal_mul hM.le,
    ← ENNReal.ofReal_add (by positivity : 0≤1/δ*(hi-lo))
      (mul_nonneg hM.le (integral_nonneg (density_nonneg C q)))] at h
  have hi' := (lintegral_ofReal_ne_top_iff_integrable hv nn).1 ((lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne)
  refine ⟨hi',?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' nn] at h
  have mass := density_mass_le C hq₀ hq hr
  have k0 : 0≤ 1/δ*(hi-lo)+M*∫ x in Icc lo hi, density C q x := by
    have hnn : 0 ≤ ∫ x in Icc lo hi, density C q x := integral_nonneg (density_nonneg C q)
    positivity
  have hvb := (ENNReal.ofReal_le_ofReal_iff k0).1 h
  rw [show (hi-lo)/δ=(1/δ)*(hi-lo) by ring]
  exact hvb.trans (add_le_add_right (mul_le_mul_of_nonneg_left mass hM.le) _)

theorem small_speed_total_length {a lo hi q M δ : ℝ} {L v D : ℝ → ℝ} (C : Finset ℝ)
    (hq₀ : 0≤q) (hq : q<1) (hM : 0<M) (hδ : 0<δ)
    (hac : ∀ b, a≤b → AbsolutelyContinuousOnInterval L a b)
    (hl : ∀ t, a≤t → lo≤L t) (hu : L a≤hi)
    (hv : AEStronglyMeasurable v (volume.restrict (Ioi a)))
    (hd : ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt L (-D t) t ∧ 0≤v t ∧ v t^2≤D t ∧
      (0<v t → v t≤δ → ∃ c∈C, |L t-c|^q ≤ M*v t)) :
    IntegrableOn v (Ioi a) ∧ (∫ t in Ioi a, v t) ≤
      (hi-lo)/δ + M*(C.card*(hi-lo+2/(1-q))) := by
  apply total_of_parts (hd.mono fun _ h => h.2.1)
  intro b hb
  have sub : Ioc a b ⊆ Ioi a := fun _ h => h.1
  exact small_speed_length C hb hq₀ hq hM hδ (hac b hb) (hl b hb) hu
    (hv.mono_measure (Measure.restrict_mono sub le_rfl)) (ae_restrict_of_ae_restrict_of_subset sub hd)

end CircleStrataLength
