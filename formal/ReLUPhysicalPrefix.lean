module
public import ReLUDefectMeasurable
import all ReLUPopulationReplacement
import all ReLURowTail
import all ReLUDriftReduction
import all ReLUMirroredLocalization
import all ReLUUniformTracking
import Mathlib.Tactic

/-! Finite observation windows for the actual signed endpoint law. All truncations
of time, including the tail, are integrable over the same localized physical seeds. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace CircleFiniteWidth.ReLUPhysicalPrefix
open ReLUExperiment ReLUProjectedDrift ReLUPopulationReplacement ReLURowTail
open ReLUMirroredLocalization ReLUUniformTracking ReLULocalization ReLUTubeProbability

def single {N L : ℕ} [NeZero N] (y : Fin N → ℝ) (Z : Trajectories L) (g : GateFamily N L)
    (q : Bool) (T : ℝ) := ∫ z in typicalSet y L, ∫ t in Ioc 0 T,
      populationDefect y q (initial z) (Z q z t) t (g q z t) ∂volume ∂law L

def scaled {N L : ℕ} [NeZero N] (y : Fin N → ℝ) (Z : Trajectories L) (g : GateFamily N L) (T : ℝ) :=
  SmoothBias.paired N (fun q => sqrt (2*(L:ℝ))*single y Z g q T)

private theorem product_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    [SFinite ν] {f : Ω × ℝ → ℝ} {k : Ω → ℝ} {w : ℝ → ℝ}
    (mf : Measurable f) (ki : Integrable k μ) (wi : Integrable w ν)
    (cap : ∀ᵐ z ∂μ, ∀ᵐ t ∂ν, |f (z,t)| ≤ k z*w t) : Integrable f (μ.prod ν) := by
  have i : ∀ᵐ z ∂μ, Integrable (fun t => f (z,t)) ν := by
    filter_upwards [cap] with z hz
    exact (wi.const_mul (k z)).mono' ((mf.comp measurable_prodMk_left).aestronglyMeasurable) hz
  apply (integrable_prod_iff mf.aestronglyMeasurable).2
  refine ⟨i,(ki.mul_const (∫ t,w t ∂ν)).mono'
    (mf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_⟩
  filter_upwards [i,cap] with z hi hz
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),←integral_const_mul]
  exact integral_mono_ae hi.norm (wi.const_mul _) hz

set_option maxHeartbeats 900000 in
private theorem integrability {N L : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (hL : 0<L)
    {y : Fin N → ℝ} {Z : Trajectories L} (P : Physical y Z) {g : GateFamily N L}
    (q : Bool) (mg : Measurable (Function.uncurry (g q))) (rep : ∀ z, Represents y (SmoothBias.rate q) (Z q z) (g q z))
    (small : radius y L ≤ 1) (budget : trackingRadius y L ≤ contraction N) (T : ℝ) :
    let G := (law L).restrict (typicalSet y L)
    let d := fun p : Sample L × ℝ => defect y (SmoothBias.rate q) (initial p.1) (Z q p.1 p.2) (g q p.1 p.2)
    let f := fun p : Sample L × ℝ => populationDefect y q (initial p.1) (Z q p.1 p.2) p.2 (g q p.1 p.2)
    Integrable d (G.prod (volume.restrict (Ioi 0))) ∧ Integrable (d-f) (G.prod (volume.restrict (Ioc 0 T))) := by
  intro G d f
  let τ := SmoothBias.rate q
  let c := contraction N
  let ρ := radius y L
  let R := initialSize y
  let E := trackingRadius y L
  have hc : 0<c := contraction_pos (NeZero.pos N)
  have hr : 0≤R := norm_nonneg _
  have hρ : 0≤ρ := by dsimp [ρ,radius,radiusFactor]; positivity
  have hrad := (radial_sample_mean hL).1
  have hatom := (atom_mean (N:=N) hL τ).1
  have meas := ReLUDefectMeasurable.both hL P q mg
  let D := fun p : Sample L × ℝ => defect y τ (initial p.1) (ReLUGateSelection.extended Z q p.1 p.2) (g q p.1 p.2)
  let F := fun p : Sample L × ℝ => populationDefect y q (initial p.1) (ReLUGateSelection.extended Z q p.1 p.2) p.2 (g q p.1 p.2)
  have eq (p : Sample L × ℝ) (h : 0≤p.2) : D p=d p ∧ F p=f p := by
    simp only [D,F,ReLUGateSelection.extended,max_eq_left h,d,f,τ,and_self]
  have hz := ae_restrict_mem (μ:=law L) (typicalSet_measurable y hL)
  have nz := ae_restrict_of_ae (s:=typicalSet y L) (hidden_ae L)
  have good : ∀ z∈typicalSet y L, SeedBounds y z (1/sqrt (widthRoot L)) :=
    fun _ hz => seed_bounds hL y (by positivity) hz
  constructor
  · let k := fun z : Sample L => (rowFactor τ*empiricalRadius (initial z)+(112/c)*atomAverage N τ z)*ρ*R
    have ki : Integrable k G := ((((hrad.const_mul _).add (hatom.const_mul _)).mul_const _).mul_const _).restrict
    have hi : Integrable D (G.prod (volume.restrict (Ioi 0))) := by
      apply product_bound meas.1 ki (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0)
      filter_upwards [hz,nz] with z hz nz
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,ae_restrict_of_ae (rep z)] with t ht hg
      have ht' : 0<t := ht
      change |D (z,t)| ≤ k z*exp (-c*t)
      rw [(eq (z,t) ht'.le).1]
      exact local_point hL P q z t ht'.le (physical_localize hn ho hL P (good z hz) small budget q ht'.le)
        small hρ nz _ (hg ht').1
    apply hi.congr
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (μ:=(law L).prod volume) ((typicalSet_measurable y hL).prod measurableSet_Ioi)] with p hp
    exact (eq p hp.2.le).1
  · let k := fun z : Sample L => (rowFactor τ*empiricalRadius (initial z)+112*(1+2*‖populationProjection N q‖))*(ρ*E*(R/c))
    have ki : Integrable k G := (((hrad.const_mul _).add (integrable_const _)).mul_const _).restrict
    have hi : Integrable (D-F) (G.prod (volume.restrict (Ioc 0 T))) := by
      apply product_bound (meas.1.sub meas.2) ki (integrable_const (1:ℝ))
      filter_upwards [hz,nz] with z hz nz
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,ae_restrict_of_ae (rep z)] with t ht hg
      have ht' : 0<t := ht.1
      change |D (z,t)-F (z,t)| ≤ k z*1
      rw [(eq (z,t) ht'.le).1,(eq (z,t) ht'.le).2,mul_one]
      exact local_difference hn ho hL P q z hz small budget nz t ht'.le _ (hg ht').1
    apply hi.congr
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (μ:=(law L).prod volume) ((typicalSet_measurable y hL).prod measurableSet_Ioc)] with p hp
    exact congrArg₂ (·-·) (eq p hp.2.1.le).1 (eq p hp.2.1.le).2

private theorem truncate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {d f : Ω × ℝ → ℝ} {T : ℝ} (hT : 0≤T)
    (di : Integrable d (μ.prod (volume.restrict (Ioi 0))))
    (ei : Integrable (d-f) (μ.prod (volume.restrict (Ioc 0 T)))) :
    |(∫ z, ∫ t in Ioi 0, d (z,t) ∂volume ∂μ) - ∫ z, ∫ t in Ioc 0 T, f (z,t) ∂volume ∂μ| ≤
      (∫ z, ∫ t in Ioi T, |d (z,t)| ∂volume ∂μ) + ∫ z, ∫ t in Ioc 0 T, |d (z,t)-f (z,t)| ∂volume ∂μ := by
  let B := Ioc 0 T
  let A := Ioi T
  have db : Integrable d (μ.prod (volume.restrict B)) :=
    di.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
  have da : Integrable d (μ.prod (volume.restrict A)) :=
    di.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioi_subset_Ioi hT) le_rfl))
  have fb : Integrable f (μ.prod (volume.restrict B)) := by simpa using db.sub ei
  change |(∫ z, ∫ t in Ioi 0,d (z,t) ∂volume ∂μ)- ∫ z, ∫ t in B,f (z,t) ∂volume ∂μ| ≤
    (∫ z, ∫ t in A,|d (z,t)| ∂volume ∂μ)+ ∫ z, ∫ t in Ioc 0 T,|(d-f) (z,t)| ∂volume ∂μ
  rw [←integral_sub di.integral_prod_left fb.integral_prod_left, ←integral_add da.abs.integral_prod_left ei.abs.integral_prod_left]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae ((di.integral_prod_left.sub fb.integral_prod_left).abs)
    (da.abs.integral_prod_left.add ei.abs.integral_prod_left)
  filter_upwards [db.prod_right_ae,da.prod_right_ae,fb.prod_right_ae] with z wb wa wf
  have split := setIntegral_union (disjoint_left.mpr (fun _ hu hv => (not_lt_of_ge hu.2) hv) : Disjoint B A)
    measurableSet_Ioi wb wa
  rw [Ioc_union_Ioi_eq_Ioi hT] at split
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [split, show (∫ t in B,d (z,t))+(∫ t in A,d (z,t))-(∫ t in B,f (z,t)) =
    (∫ t in A,d (z,t))+((∫ t in B,d (z,t))-(∫ t in B,f (z,t))) by ring, ←integral_sub wb wf]
  exact (abs_add_le _ _).trans (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs)

private theorem copy_error {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (y : Fin N → ℝ) (q : Bool)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L, Physical y (Z L)) (g : (L : ℕ) → GateFamily N L)
    (mg : ∀ L, Measurable (Function.uncurry (g L q)))
    (rep : ∀ L z, Represents y (SmoothBias.rate q) (Z L q z) (g L q z)) :
    ∃ C : ℝ, 0≤C ∧ ∀ T : ℝ, 0≤T → ∀ δ : ℝ, 0<δ → ∀ᶠ L : ℕ in atTop,
      |sqrt (2*(L:ℝ))*((∫ z in typicalSet y L, integralDefect y (Z L) (g L) q z ∂law L)
        - single y (Z L) (g L) q T)| ≤ C*exp (-(contraction N)*T)+δ := by
  obtain ⟨C,hC,H⟩ := expected_tail_scaled hn ho y q
  refine ⟨C,hC,?_⟩
  intro T hT δ hδ
  have e := expected_replacement hn ho y q T hT Z P (fun L => g L q) (fun L z _ => rep L z)
  filter_upwards [H,e.eventually_lt_const hδ,typical_budget y,eventually_gt_atTop (0:ℕ)] with L hc he b hL
  have hi := integrability hn ho hL (P L) q (mg L) (rep L) b.1 b.2 T
  have x := truncate hT hi.1 hi.2
  have hh := hc (Z L) (P L) (g L q) (fun z _ => rep L z) T hT
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left x (sqrt_nonneg _)).trans
  rw [mul_add]
  exact add_le_add hh he.le

/-- On each fixed observation window the true paired endpoint can be replaced by the
finite population-projected drift, with an exponentially decreasing remainder in the
cutoff and a width error tending to zero. -/
theorem endpoint_prefix {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (y : Fin N → ℝ)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L, Physical y (Z L)) (g : (L : ℕ) → GateFamily N L)
    (mg : ∀ L q, Measurable (Function.uncurry (g L q)))
    (rep : ∀ L q z, Represents y (SmoothBias.rate q) (Z L q z) (g L q z)) :
    ∃ C : ℝ, 0≤C ∧ ∀ T : ℝ, 0≤T → ∀ δ : ℝ, 0<δ → ∀ᶠ L : ℕ in atTop,
      |sqrt (2*(L:ℝ))*shortfall y (Z L) - scaled y (Z L) (g L) T| ≤ C*exp (-(contraction N)*T)+δ := by
  obtain ⟨A,ha,h₀⟩ := copy_error hn ho y false Z P g (fun L => mg L false) (fun L => rep L false)
  obtain ⟨B,hb,h₁⟩ := copy_error hn ho y true Z P g (fun L => mg L true) (fun L => rep L true)
  refine ⟨(N:ℝ)^2*(A+B), by positivity, ?_⟩
  intro T hT δ hδ
  let n := (N:ℝ)^2
  have hn' : 0<n := by dsimp [n]; positivity
  let η := δ/(4*n)
  have hη : 0<η := by dsimp [η]; positivity
  have init := (physical_reduction hn ho y Z P g rep).abs
  rw [abs_zero] at init
  filter_upwards [h₀ T hT η hη,h₁ T hT η hη,init.eventually_lt_const (by linarith : 0<δ/2),
    typical_budget y,eventually_gt_atTop (0:ℕ)] with L e₀ e₁ h b hL
  let μ := (law L).restrict (typicalSet y L)
  let D := fun q => ∫ z, integralDefect y (Z L) (g L) q z ∂μ
  let w := sqrt (2*(L:ℝ))
  let V := fun q => single y (Z L) (g L) q T
  have hi (q : Bool) : Integrable (integralDefect y (Z L) (g L) q) μ := (integrability hn ho hL (P L) q (mg L q) (rep L q) b.1 b.2 T).1.integral_prod_left
  have eq : (∫ z, SmoothBias.paired N (fun q => integralDefect y (Z L) (g L) q z) ∂μ)=n*(D false-D true) := by
    unfold SmoothBias.paired
    rw [integral_const_mul,integral_sub (hi false) (hi true)]
  change |w*(shortfall y (Z L)-(∫ z, SmoothBias.paired N (fun q => integralDefect y (Z L) (g L) q z) ∂μ))| < δ/2 at h
  rw [eq] at h
  change |w*(D false-V false)|≤_ at e₀
  change |w*(D true-V true)|≤_ at e₁
  change |w*shortfall y (Z L)-n*(w*V false-w*V true)|≤_
  rw [show w*shortfall y (Z L)-n*(w*V false-w*V true) =
    w*(shortfall y (Z L)-n*(D false-D true))+n*(w*(D false-V false)-w*(D true-V true)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul n _,abs_of_pos hn']
  apply (add_le_add h.le (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add e₀ e₁)) hn'.le)).trans
  change δ/2+n*(A*exp (-(contraction N)*T)+η + (B*exp (-(contraction N)*T)+η)) ≤ n*(A+B)*exp (-(contraction N)*T)+δ
  dsimp [η]
  apply le_of_eq
  field_simp
  ring

end CircleFiniteWidth.ReLUPhysicalPrefix
