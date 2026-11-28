module
public import ReLURadialFixed
public import ReLUCartesianAverage
public import ReLUGateSelection
import all ReLUPhysicalPrefix
import all ReLUGateSelection
import all ReLURadialFixed
import all ReLURadialMajorant
import all ReLUTubeProbability
import all ReLURowTail
import all ReLUMirroredLocalization
import all ReLUMarkedConvergence
import all ReLUExperiment
import all ReLUBulk
import all CircleFlowPath
import all CircleTangentDrift
import Mathlib.Tactic

/-! The moving angular query row is negligible at inverse-root-width scale.
The two particles are averaged together before integrating the Gaussian draws. -/
@[expose] public section
noncomputable section
open Classical Filter Set MeasureTheory Real MirrorParity CircleFlowPath CircleTangentDrift
open CircleStrataDynamics (widthScale)
open scoped Topology
namespace CircleFiniteWidth.ReLURadialMean
open ReLUExperiment ReLUTubeMeasure ReLUMirroredLocalization ReLURadialFixed ReLUFaceSamples
open ReLUUniformTracking ReLUTubeProbability ReLURowTail ReLUTargetModes

def pair {L : ℕ} (τ : ℝ) (x : Plane) (z : Sample L) (v : State (L+L)) (j : Fin L) :=
  change τ x (initial z) v (particle j false)+change τ x (initial z) v (particle j true)

def total {L : ℕ} (τ : ℝ) (x : Plane) (z : Sample L) (v : State (L+L)) :=
  (∑ j, pair τ x z v j)/(L+L:ℝ)

theorem total_eq {N L : ℕ} (hL : 0<L) (τ : ℝ) (u : Fin N) (z : Sample L) (v : State (L+L))
    {g : Fin N→Fin (L+L)→ℝ} (ag : gridGates v g) :
    populationRow τ v g u-populationRow τ (initial z) (startGates (initial z)) u =
      total τ (circleInput N u) z v := by
  change meanEntry _ _ _ _ _-meanEntry _ _ _ _ _=_
  rw [ReLURadialAtom.meanEntry_eq (by omega),ReLURadialAtom.meanEntry_eq (by omega),←sub_div,←Finset.sum_sub_distrib]
  simp only [value_eq _ _ _ _ _ (ag _ _),value_eq _ _ _ _ _ (startGates_admissible _ _ _)]
  rw [Fin.sum_univ_add,←Finset.sum_add_distrib,Nat.cast_add]
  rfl

theorem measurable_pair {N L : ℕ} (τ : ℝ) (x : Plane) (j : Fin L) (q : Bool) {y : Fin N→ℝ}
    {Z : Trajectories L} (P : Physical y Z) {t : ℝ} (ht : 0≤t) :
    Measurable (fun z => pair τ x z (Z q z t) j) := by
  have st : Measurable (initial (L:=L)) := by simpa only [P.initial] using P.measurable_state q 0 le_rfl
  have neu {f : Sample L → State (L+L)} (mf : Measurable f) (l : Fin (L+L)) :
      Measurable (fun z => ReLUBulk.neuron (f z) l) :=
    ((measurable_pi_apply (l,0)).comp mf).prodMk (((measurable_pi_apply (l,1)).comp mf).prodMk ((measurable_pi_apply (l,2)).comp mf))
  exact (((measurable_value τ x).comp (neu (P.measurable_state q t ht) _)).sub ((measurable_value τ x).comp (neu st _))).add
    (((measurable_value τ x).comp (neu (P.measurable_state q t ht) _)).sub ((measurable_value τ x).comp (neu st _)))

theorem radius_scale {N : ℕ} (y : Fin N→ℝ) (L : ℕ) : radius y L=radiusFactor y*physicalScale L := by
  simp [radius,physicalScale,div_eq_mul_inv,Nat.cast_add,two_mul]

theorem reflect_majorant (p : Param) : radialMajorant (reflect p)=radialMajorant p := by
  simp [radialMajorant,size]

theorem pair_bound {N L : ℕ} (τ : ℝ) (u : Fin N) (z : Sample L) (v : State (L+L))
    {ρ : ℝ} (hρ : 0≤ρ) (hu : ρ≤1) (tube : Tube ρ (initial z) v) (j : Fin L)
    (rad : 0<hiddenRadius (z j).2) :
    |pair τ (circleInput N u) z v j| ≤ 2*rowFactor τ*ρ*radialMajorant (z j) := by
  have hp := (mirror_sample z j).1
  have hm := (mirror_sample z j).2
  have a := first_order (τ:=τ) (particle j false) hρ hu (grid_unit u) tube (by rw [hp];exact rad)
  have b := first_order (τ:=τ) (particle j true) hρ hu (grid_unit u) tube (by rw [hm];exact rad)
  rw [hp] at a
  rw [hm,reflect_majorant] at b
  exact (abs_add_le ..).trans ((add_le_add a b).trans_eq (by ring))

theorem row_uniform {N : ℕ} [NeZero N] (hn : 3≤N) (odd : Odd N) (β : ℝ) (q : Bool)
    (T : ℝ) (ht : 0≤T) (u : Fin N) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ L : ℕ in atTop, ∀ (Z : Trajectories L), Physical (target N β) Z → ∀ t∈Icc 0 T,
    (∫ z in typicalSet (target N β) L, |total (SmoothBias.rate q) (circleInput N u) z (Z q z t)| ∂law L)
       ≤ δ*physicalScale L := by
  let y := target N β
  let τ := SmoothBias.rate q
  let x := circleInput N u
  have hc := contraction_pos (NeZero.pos N)
  have initN : 0 ≤ initialSize y := norm_nonneg _
  have R : 0≤radiusFactor y := by unfold radiusFactor; positivity
  have rf : 0≤rowFactor τ := by unfold rowFactor; positivity
  have ρ : Tendsto (radius y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop widthRoot_infty
  have locEvent := (typical_localization hn odd y).and (ρ.eventually_le_const (by norm_num : (0:ℝ)<1))
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp locEvent
  have violation : ∀ᶠ L : ℕ in atTop, ∀ Z : Trajectories (L+1), Physical y Z → ∀ t∈Icc 0 T,
      (∫ z in typicalSet y (L+1), |total τ x z (Z q z t)| ∂law (L+1)) ≤ δ * physicalScale (L+1) := by
    by_contra! b
    classical
    let S := fun n => ∃ Z : Trajectories (n+1), Physical y Z ∧ ∃ t∈Icc 0 T,
      δ*physicalScale (n+1)<∫ z in typicalSet y (n+1), |total τ x z (Z q z t)| ∂law (n+1)
    have chooseAll (n : ℕ) : ∃ Z : Trajectories (n+1), Physical y Z ∧ ∃ t∈Icc 0 T,
      S n → δ*physicalScale (n+1)<∫ z in typicalSet y (n+1), |total τ x z (Z q z t)| ∂law (n+1) := by
      by_cases yes : S n
      · obtain ⟨Z,P,t,h,v⟩ := yes;exact ⟨Z,P,t,h,fun _ => v⟩
      · obtain ⟨Z,P⟩ := exists_physical (L:=n+1) y
        exact ⟨Z,P,0,⟨le_rfl,ht⟩,fun f => (yes f).elim⟩
    choose Z P t tI viol using chooseAll
    let G := fun n : ℕ => typicalSet y (n+1)
    let A := fun (n : ℕ) (j : Fin (n+1)) (z : Sample (n+1)) =>
      if L₀≤n+1 ∧ z∈G n then |pair τ x z (Z n q z (t n)) j|/physicalScale (n+1) else 0
    let C := 2*rowFactor τ*radiusFactor y
    have CP : 0≤C := mul_nonneg (mul_nonneg (by norm_num) rf) R
    have BI : Integrable (fun p => C*radialMajorant p) SmoothCoercivity.gaussianParam :=
      (memLp_one_iff_integrable.mp (by simpa using radialMajorant_memLp (s:=1) (by norm_num) (by norm_num))).const_mul C
    have epos (n : ℕ) : 0<physicalScale (n+1) := by unfold physicalScale;positivity
    have ma (n j) : Measurable (A n j) := Measurable.ite
      ((MeasurableSet.const _).inter (typicalSet_measurable y (Nat.succ_pos n)))
      (((measurable_pair τ x j q (P n) (tI n).1).abs).div_const _) measurable_const
    have dom : ∀ᵐ p ∂SmoothCoercivity.gaussianParam, ∀ n j z,z j=p → |A n j z|≤C*radialMajorant p := by
      filter_upwards [sample_regular u] with p hp
      intro n j z mj
      dsimp only [A]
      split_ifs with yes
      · have loc := (h₀ _ yes.1).1 (Z n) (P n) z yes.2 q (t n) (tI n).1
        have tube := loc.tube (t n) ⟨(tI n).1,le_rfl⟩
        rw [(P n).initial] at tube
        have rpos : 0≤radius y (n+1) := by rw [radius_scale];exact mul_nonneg R (epos n).le
        have bd := pair_bound τ u z _ rpos (h₀ _ yes.1).2 tube j (mj ▸ hp.1)
        rw [radius_scale,mj] at bd
        rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (epos n).le),div_le_iff₀ (epos n)]
        exact bd.trans_eq (by dsimp only [C];ring)
      · simpa only [abs_zero] using mul_nonneg CP (radial_nonneg p)
    have stable : ∀ᵐ p ∂SmoothCoercivity.gaussianParam, ∀ η : ℝ,0<η → ∀ᶠ n : ℕ in atTop,
        ∀ j z,z j=p → |A n j z|≤η := by
      filter_upwards [sample_regular u] with p hp
      obtain ⟨K,_,est⟩ := fixed_pair hn odd u β q T ht p hp.1 hp.2
      intro η hη
      have shrink := (ρ.const_mul K).eventually_le_const (show K*0<η by simpa using hη)
      have up := tendsto_add_atTop_nat 1
      filter_upwards [up.eventually est,up.eventually shrink] with n hn' small
      intro j z mj
      dsimp only [A]
      split_ifs with yes
      · have bd := hn' (Z n) (P n) z yes.2 j mj (t n) (tI n)
        rw [width_scale] at bd
        rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (epos n).le),div_le_iff₀ (epos n)]
        apply bd.trans
        calc K*physicalScale (n+1)*radius y (n+1) = (K*radius y (n+1))*physicalScale (n+1) := by ring
               _ ≤ η*physicalScale (n+1) := mul_le_mul_of_nonneg_right small (epos n).le
      · simpa using hη.le
    have cv := ReLUCartesianAverage.average_zero A ma _ BI dom stable
    have controlled : ∀ᶠ n in atTop, ¬ S n := by
      filter_upwards [cv.eventually_le_const hδ,eventually_ge_atTop L₀] with n av n₀
      intro Sn
      let V := fun z : Sample (n+1) => (∑ j,A n j z)/((n+1:ℕ):ℝ)
      have ai (j : Fin (n+1)) : Integrable (A n j) (law (n+1)) := by
        have push := measurePreserving_eval (fun _ : Fin (n+1) => SmoothCoercivity.gaussianParam) j
        apply (push.integrable_comp_of_integrable BI).mono' (ma n j).aestronglyMeasurable
        filter_upwards [push.quasiMeasurePreserving.tendsto_ae.eventually dom] with z zz
        exact zz n j z rfl
      have vi : Integrable V (law (n+1)) := (integrable_finsetSum _ fun j _ => ai j).div_const _
      have an (j : Fin (n+1)) (z : Sample (n+1)) : 0≤A n j z := by
        dsimp only [A];split_ifs
        · exact div_nonneg (abs_nonneg _) (epos n).le
        · exact le_rfl
      have vn (z : Sample (n+1)) : 0≤V z := div_nonneg (Finset.sum_nonneg fun j _ => an j z) (by positivity)
      have comp (z : Sample (n+1)) (good : z∈G n) :
          |total τ x z (Z n q z (t n))|/physicalScale (n+1)≤V z := by
        have yes : L₀≤n+1 ∧ z∈G n := ⟨by omega,good⟩
        have az (j : Fin (n+1)) : A n j z=|pair τ x z (Z n q z (t n)) j|/physicalScale (n+1) := by simp [A,yes.1,yes.2]
        simp only [total,abs_div,abs_of_nonneg (show 0≤((n+1:ℕ):ℝ)+((n+1:ℕ):ℝ) by positivity),V,az,←Finset.sum_div]
        have step := div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs (fun j => pair τ x z (Z n q z (t n)) j) Finset.univ)
          (show 0≤((n+1:ℕ):ℝ)+((n+1:ℕ):ℝ) by positivity)
        apply (div_le_div_of_nonneg_right step (epos n).le).trans
        rw [div_right_comm]
        apply div_le_div_of_nonneg_left (div_nonneg (Finset.sum_nonneg (fun j _ => abs_nonneg _)) (epos n).le) (show 0<((n+1:ℕ):ℝ) by positivity)
        linarith only [show (0:ℝ)≤((n+1:ℕ):ℝ) by positivity]
      have le := integral_mono_of_nonneg (μ:=(law (n+1)).restrict (G n))
        (ae_of_all _ fun _ => div_nonneg (abs_nonneg _) (epos n).le) vi.restrict
        ((ae_restrict_mem (typicalSet_measurable y (Nat.succ_pos n))).mono comp)
      rw [integral_div] at le
      have bound := le.trans ((setIntegral_le_integral vi (ae_of_all _ vn)).trans av)
      exact (viol n Sn).not_ge ((div_le_iff₀ (epos n)).mp bound)
    exact b controlled
  obtain ⟨n,nh⟩ := eventually_atTop.mp violation
  filter_upwards [eventually_ge_atTop (n+1)] with L hL
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
  exact nh k (by omega)
/-- Joint seed/time integrability of the physical circle row, prior to using
the uniform fixed-time estimate and Fubini on the training interval. -/
theorem joint_integrable {N : ℕ} [NeZero N] (hn : 3≤N) (odd : Odd N) (β : ℝ) (q : Bool)
    (T : ℝ) (ht : 0≤T) (u : Fin N) :
    ∀ᶠ L : ℕ in atTop, ∀ Z : Trajectories L, Physical (target N β) Z →
      Integrable (fun p : Sample L × ℝ => total (SmoothBias.rate q) (circleInput N u) p.1 (Z q p.1 p.2))
        (((law L).restrict (typicalSet (target N β) L)).prod (volume.restrict (Ioc 0 T))) := by
  let y := target N β
  let τ := SmoothBias.rate q
  let x := circleInput N u
  have ρ : Tendsto (radius y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop widthRoot_infty
  filter_upwards [eventually_gt_atTop (0:ℕ),typical_localization hn odd y,ρ.eventually_le_const (by norm_num : (0:ℝ)<1)] with L hL loc sm
  intro Z P
  let G := typicalSet y L
  let μ := (law L).restrict G
  let ν := volume.restrict (Ioc 0 T)
  let F := fun (j : Fin L) (p : Sample L × ℝ) => pair τ x p.1 (ReLUGateSelection.extended Z q p.1 p.2) j
  have st : Measurable (fun p : Sample L × ℝ => initial p.1) :=
    (show Measurable (initial (L:=L)) by simpa only [P.initial] using P.measurable_state q 0 le_rfl).comp measurable_fst
  have neu {f : Sample L × ℝ → State (L+L)} (mf : Measurable f) (j : Fin (L+L)) :
      Measurable (fun z => ReLUBulk.neuron (f z) j) :=
    ((measurable_pi_apply (j,0)).comp mf).prodMk (((measurable_pi_apply (j,1)).comp mf).prodMk ((measurable_pi_apply (j,2)).comp mf))
  have mz := ReLUGateSelection.extended_measurable P q
  have mf (j : Fin L) : Measurable (F j) :=
    (((measurable_value τ x).comp (neu mz _)).sub ((measurable_value τ x).comp (neu st _))).add
      (((measurable_value τ x).comp (neu mz _)).sub ((measurable_value τ x).comp (neu st _)))
  have hρ : 0≤radius y L := by
    have hc := contraction_pos (NeZero.pos N);have hr : 0 ≤ initialSize y := norm_nonneg _
    unfold radius radiusFactor;positivity
  have fi (j : Fin L) : Integrable (F j) (μ.prod ν) := by
    have ev := measurePreserving_eval (fun _ : Fin L => SmoothCoercivity.gaussianParam) j
    have radI : Integrable radialMajorant SmoothCoercivity.gaussianParam :=
      memLp_one_iff_integrable.mp (by simpa using radialMajorant_memLp (s:=1) (by norm_num) (by norm_num))
    let k := fun z : Sample L => (2*rowFactor τ*radius y L)*radialMajorant (z j)
    have ki : Integrable k μ := ((ev.integrable_comp_of_integrable radI).const_mul _).restrict
    apply ReLUPhysicalPrefix.product_bound (mf j) ki (integrable_const (1:ℝ))
    filter_upwards [ae_restrict_mem (typicalSet_measurable y hL),ae_restrict_of_ae
      (ev.quasiMeasurePreserving.tendsto_ae.eventually (sample_regular u))] with z good rad
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t inT
    have tube := (loc Z P z good q T ht).tube t ⟨inT.1.le,inT.2⟩
    rw [P.initial] at tube
    simpa only [F,ReLUGateSelection.extended,max_eq_left inT.1.le,k,mul_one] using
      pair_bound τ u z _ hρ sm tube j rad.1
  have I := (integrable_finsetSum Finset.univ fun j _ => fi j).div_const (L+L:ℝ)
  apply I.congr
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem ((typicalSet_measurable y hL).prod measurableSet_Ioc)] with p hp
  change (∑ j,F j p)/(L+L:ℝ)=_
  simp only [F,ReLUGateSelection.extended,max_eq_left hp.2.1.le,total,x,τ]

end CircleFiniteWidth.ReLURadialMean
