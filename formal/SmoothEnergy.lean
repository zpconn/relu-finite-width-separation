module

public import CircleTangentDrift
public import Mathlib.MeasureTheory.Function.L2Space
public import CircleInitializationConcentration
import all CircleFlowPath
import all CircleTangentDrift
import all CircleInitializationConcentration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Finite-time energy control on exceptional initializations. The parameter
size is the sum of squares over all three Cartesian coordinates, without
an empirical-width normalization. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory CircleFlowPath CircleTangentDrift
open scoped NNReal
namespace CircleFiniteWidth.SmoothEnergy

def size {m : ℕ} (z : State m) := ∑ j, length z j ^ 2
def radius {m : ℕ} (z : State m) := sqrt (size z)

theorem size_eq {m : ℕ} (z : State m) : size z = ∑ p, (z p)^2 := by
  simp [size,Fintype.sum_prod_type,length_sq,Fin.sum_univ_three]

theorem radius_sq {m : ℕ} (z : State m) : radius z^2=size z :=
  sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Scalar displacement from squared-velocity dissipation, including T=0. -/
theorem interval_displacement_sq {T : ℝ} (ht : 0≤T) {v : ℝ → ℝ}
    (hi : IntervalIntegrable v volume 0 T) (hs : IntervalIntegrable (fun t => (v t)^2) volume 0 T) :
    (∫ t in 0..T, v t)^2 ≤ T*(∫ t in 0..T, (v t)^2) := by
  rcases ht.eq_or_lt with ht|ht
  · simp [←ht]
  let d := ∫ t in 0..T, v t
  have hp : 0 ≤ ∫ t in 0..T, T^2*(v t)^2-(2*T*d)*v t+d^2 := by
    apply intervalIntegral.integral_nonneg ht.le
    intro t _
    nlinarith [sq_nonneg (T*v t-d)]
  rw [intervalIntegral.integral_add ((hs.const_mul _).sub (hi.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub (hs.const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hp
  change 0≤T^2*_-(2*T*d)*d+T*d^2 at hp
  change d^2≤_
  apply le_of_mul_le_mul_left (a:=T) _ ht
  linarith

theorem displacement_from_energy {m : ℕ} (z : ℝ → State m) {T E : ℝ} (ht : 0≤T)
    (hac : ∀ k, AbsolutelyContinuousOnInterval (fun t => z t k) 0 T)
    (hs : ∀ k, IntervalIntegrable (fun t => deriv (fun t => z t k) t ^2) volume 0 T)
    (energy : (∑ k, ∫ t in 0..T, deriv (fun t => z t k) t ^2) ≤ E) :
    radius (z T-z 0) ≤ sqrt (T*E) := by
  have hk (k : Coord m) : (z T k-z 0 k)^2 ≤ T*(∫ t in 0..T, deriv (fun t => z t k) t^2) := by
    have h := interval_displacement_sq ht (hac k).intervalIntegrable_deriv (hs k)
    rwa [(hac k).integral_deriv_eq_sub] at h
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hk k)
  rw [←Finset.mul_sum] at hsum
  exact sqrt_le_sqrt ((size_eq _).le.trans (hsum.trans (mul_le_mul_of_nonneg_left energy ht)))

def prediction {m : ℕ} (σ : ℝ → ℝ) (z : State m) (x : ℝ×ℝ) :=
  (∑ j, z (j,0)*σ (pre z j x))/sqrt (m:ℝ)

def circleReadout {m : ℕ} (σ : ℝ → ℝ) (z : State m) :=
  (∫ t in 0..2*π, prediction σ z (cos t,sin t))/(2*π)

/-- Uniform in the query for every unit input, with the actual total-width factor. -/
theorem prediction_difference {m : ℕ} (hm : 0<m) {σ : ℝ → ℝ} {K : ℝ} (hk : 0≤K)
    (hlip : ∀ u v, |σ u-σ v|≤K*|u-v|) (z z₀ : State m) (x : ℝ×ℝ) (hx : UnitInput x) :
    |prediction σ z x - prediction σ z₀ x| ≤ radius (z-z₀)*
      (|σ 0|+(2*K*radius z₀+K*radius (z-z₀))/sqrt (m:ℝ)) := by
  let d := z-z₀
  have hd (j : Fin m) : |pre z j x - pre z₀ j x| ≤ length d j := by
    rw [←show pre d j x=pre z j x-pre z₀ j x by simp [d,pre];ring]
    exact pre_bound _ _ _ hx
  have atom (j : Fin m) :
      |z (j,0)*σ (pre z j x)-z₀ (j,0)*σ (pre z₀ j x)| ≤
      |σ 0| * length d j + (2*K)*(length z₀ j*length d j) + K*(length d j)^2 := by
    let v := pre z j x
    let v₀ := pre z₀ j x
    have hact : |σ v - σ v₀| ≤ K*length d j :=
      (hlip v v₀).trans (mul_le_mul_of_nonneg_left (hd j) hk)
    have hbase : |σ v₀| ≤ |σ 0|+K*length z₀ j := by
      have h := hlip v₀ 0
      rw [sub_zero] at h
      have hh := abs_sub_le (σ v₀) (σ 0) 0
      simp only [sub_zero] at hh
      linarith [mul_le_mul_of_nonneg_left (pre_bound z₀ j x hx) hk]
    have hcur : |z (j,0)| ≤ length z₀ j+length d j := by
      have ha := abs_add_le (z₀ (j,0)) (d (j,0))
      have hb := ha.trans (add_le_add (readout_bound z₀ j) (readout_bound d j))
      simpa [d] using hb
    change |z (j,0)*σ v-z₀ (j,0)*σ v₀| ≤ _
    rw [show z (j,0)*σ v-z₀ (j,0)*σ v₀ =
      d (j,0)*σ v₀+z (j,0)*(σ v-σ v₀) by simp [d];ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul (readout_bound d j) hbase (abs_nonneg _) (sqrt_nonneg _)
    have h₂ := mul_le_mul hcur hact (abs_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    linarith
  have one : (∑ j, length d j) ≤ sqrt (m:ℝ)*radius d := by
    simpa [radius,size] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin m => (1:ℝ)) (length d)
  have mixed : (∑ j, length z₀ j*length d j) ≤ radius z₀*radius d :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => atom j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at upper
  unfold prediction
  rw [←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _),←Finset.sum_sub_distrib]
  have hp : 0<sqrt (m:ℝ) := by positivity
  apply (div_le_iff₀ hp).2
  refine (Finset.abs_sum_le_sum_abs _ _).trans (upper.trans ?_)
  have h1 := mul_le_mul_of_nonneg_left one (abs_nonneg (σ 0))
  have h2 := mul_le_mul_of_nonneg_left mixed (by positivity : 0≤2*K)
  change _ + _ + K*size d ≤ radius d*(|σ 0|+(2*K*radius z₀+K*radius d)/sqrt (m:ℝ))*sqrt (m:ℝ)
  rw [mul_assoc (radius d),add_mul,div_mul_cancel₀ _ hp.ne',←radius_sq]
  linarith

private theorem prediction_continuous {m : ℕ} {σ : ℝ → ℝ} (hc : Continuous σ) (z : State m) :
    Continuous (fun t => prediction σ z (cos t,sin t)) := by
  unfold prediction pre
  fun_prop

theorem circle_difference {m : ℕ} (hm : 0<m) {σ : ℝ → ℝ} {K : ℝ}
    (hσ : Differentiable ℝ σ) (hK : ∀ t, |deriv σ t|≤K) (z z₀ : State m) :
    |circleReadout σ z - circleReadout σ z₀| ≤ radius (z-z₀)*
      (|σ 0|+(2*K*radius z₀+K*radius (z-z₀))/sqrt (m:ℝ)) := by
  have hk := (abs_nonneg _).trans (hK 0)
  have hlip x y : |σ x-σ y|≤K*|x-y| := by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun u _ => hσ u)
        (fun u _ => (Real.norm_eq_abs _).trans_le (hK u)) (mem_univ y) (mem_univ x)
  have hc := prediction_continuous (m:=m) hσ.continuous
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π)
    (f:=fun t => prediction σ z (cos t,sin t)-prediction σ z₀ (cos t,sin t))
    (fun t _ => (Real.norm_eq_abs _).trans_le (prediction_difference hm hk hlip z z₀ _
      (by simp [UnitInput])))
  rw [intervalIntegral.integral_sub ((hc z).intervalIntegrable _ _) ((hc z₀).intervalIntegrable _ _),
    sub_zero, abs_of_pos (by positivity : (0:ℝ)<2*π), Real.norm_eq_abs] at h
  unfold circleReadout
  rw [←sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*π),div_le_iff₀ (by positivity)]
  exact h

theorem circle_from_energy {m : ℕ} (hm : 0<m) {σ : ℝ → ℝ} {K : ℝ}
    (hσ : Differentiable ℝ σ) (hK : ∀ t, |deriv σ t|≤K) (z : ℝ → State m) {T E : ℝ}
    (ht : 0≤T) (hac : ∀ k, AbsolutelyContinuousOnInterval (fun t => z t k) 0 T)
    (hs : ∀ k, IntervalIntegrable (fun t => deriv (fun t => z t k) t ^2) volume 0 T)
    (energy : (∑ k, ∫ t in 0..T, deriv (fun t => z t k) t ^2) ≤ E) :
    |circleReadout σ (z T)-circleReadout σ (z 0)| ≤ sqrt (T*E)*
      (|σ 0|+(2*K*radius (z 0)+K*sqrt (T*E))/sqrt (m:ℝ)) := by
  have hk := (abs_nonneg _).trans (hK 0)
  have hr := displacement_from_energy z ht hac hs energy
  apply (circle_difference hm hσ hK _ _).trans
  exact mul_le_mul hr (add_le_add_right
    (div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left hr hk) _) (sqrt_nonneg _)) _)
    (add_nonneg (abs_nonneg _) (div_nonneg
      (add_nonneg (mul_nonneg (by positivity) (sqrt_nonneg _)) (mul_nonneg hk (sqrt_nonneg _))) (sqrt_nonneg _)))
    (sqrt_nonneg _)

open CircleInitializationConcentration CircleEscapeBridge

/-- Array of total width L+L from L independent standard Gaussian triples. -/
def mirror {L : ℕ} (ω : Seed L) : State (L+L) := fun p =>
  Fin.addCases (fun i => ω (i,p.2)) (fun i => if p.2=0 then -ω (i,p.2) else ω (i,p.2)) p.1

theorem mirror_size {L : ℕ} (ω : Seed L) : size (mirror ω) = 2*size ω := by
  simp only [size,length_sq,Fin.sum_univ_add]
  have eq (i : Fin L) : i.addNat L = Fin.natAdd L i := Fin.ext (Nat.add_comm _ _)
  simp [mirror,two_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq i]
  simp only [Fin.addCases_right,neg_sq]

theorem seed_size {L : ℕ} (ω : Seed L) :
    size ω = ∑ i : Fin L, atomEnergy (fun k => ω (i,k)) := by
  simp only [size,length_sq,atomEnergy]

/-- The squared norm per physical neuron has expectation exactly 3, independent of width. -/
theorem mirror_mean_size {L : ℕ} (hL : 0<L) :
    (∫ ω : Seed L, size (mirror ω)/(L+L:ℝ) ∂seedLaw L) = 3 := by
  have eq (ω : Seed L) : size (mirror ω)/(L+L:ℝ) = sampleAverage atomEnergy ω := by
    rw [mirror_size,seed_size,sampleAverage]
    have hp : (0:ℝ)<L := by exact_mod_cast hL
    field_simp
    ring
  simp_rw [eq]
  exact (average_mean hL (energy_mem 2)).trans atomEnergy_mean

def normalizedSize {L : ℕ} (ω : Seed L) := size (mirror ω)/(L+L:ℝ)

theorem normalizedSize_eq {L : ℕ} (ω : Seed L) :
    normalizedSize ω = sampleAverage atomEnergy ω := by
  by_cases h : L=0
  · subst L; simp [normalizedSize,sampleAverage]
  · have hp : (0:ℝ)<L := by exact_mod_cast (Nat.pos_of_ne_zero h)
    rw [normalizedSize,mirror_size,seed_size,sampleAverage]
    field_simp
    ring

theorem normalizedSize_integrable {L : ℕ} : Integrable (normalizedSize (L:=L)) (seedLaw L) := by
  simp_rw [funext (normalizedSize_eq (L:=L))]
  exact (average_mem (energy_mem 2)).integrable (by norm_num)

/-- Width-independent RMS closure from the physical Gaussian initial size. -/
theorem mirror_rms {L : ℕ} (hL : 0<L) {F : Seed L → ℝ} (hm : AEStronglyMeasurable F (seedLaw L))
    {B : ℝ} (hB : 0≤B) (bound : ∀ᵐ ω ∂seedLaw L, |F ω|≤B*(1+sqrt (normalizedSize ω))) :
    MemLp F 2 (seedLaw L) ∧ sqrt (∫ ω, (F ω)^2 ∂seedLaw L) ≤ 3*B := by
  have hi : Integrable (fun ω : Seed L => (2*B^2)*(1+normalizedSize ω)) (seedLaw L) :=
    (integrable_const_add_iff (c:=1)).2 normalizedSize_integrable |>.const_mul _
  have le : ∀ᵐ ω ∂seedLaw L, (F ω)^2≤(2*B^2)*(1+normalizedSize ω) := by
    filter_upwards [bound] with ω hw
    have he : 0 ≤ normalizedSize ω := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hh := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB (by positivity))).2 hw
    rw [sq_abs, mul_pow] at hh
    have hh' : (1+sqrt (normalizedSize ω))^2≤2*(1+normalizedSize ω) := by
      nlinarith [sq_nonneg (1-sqrt (normalizedSize ω)), sq_sqrt he]
    exact hh.trans ((mul_le_mul_of_nonneg_left hh' (sq_nonneg B)).trans_eq (by ring))
  have hfi : Integrable (fun ω => (F ω)^2) (seedLaw L) := hi.mono' (hm.pow 2) <|
    le.mono fun ω h => (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (sq_nonneg _)).le.trans h)
  have eint := integral_mono_ae hfi hi le
  rw [integral_const_mul,integral_add (integrable_const _) normalizedSize_integrable,
    integral_const,probReal_univ,one_smul,show (∫ ω : Seed L, normalizedSize ω ∂seedLaw L)=3 from mirror_mean_size hL] at eint
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hfi, (Real.sqrt_le_left (by positivity)).2 ?_⟩
  nlinarith [sq_nonneg B]

/-- Factorization of the energy bound into a deterministic observation-time factor and the
square root of the average initial Gaussian energy. -/
theorem growth_factor {m : ℕ} (hm : 0<m) {T E K a b : ℝ} (ht : 0≤T) (he : 0≤E)
    (hk : 0≤K) (ha : 0≤a) (hb : 0≤b) :
    sqrt (T*E)*(a+(2*K*b+K*sqrt (T*E))/sqrt (m:ℝ)) ≤
      ((1+E)*(a+3*K))*(1+T)*(1+b/sqrt (m:ℝ)) := by
  have hp : 0<sqrt (m:ℝ) := by positivity
  have nh : 1≤sqrt (m:ℝ) := (Real.one_le_sqrt).2 (by exact_mod_cast hm)
  let u := sqrt (T*E)
  have hu : 0≤u := sqrt_nonneg _
  have huq : u^2=T*E := sq_sqrt (mul_nonneg ht he)
  have hprod := mul_nonneg ht he
  have hul : u ≤ (1+E)*(1+T) := by nlinarith [sq_nonneg (1-u)]
  have hte : T*E ≤ (1+E)*(1+T) := by linarith
  have hc : T*E/sqrt (m:ℝ) ≤ (1+E)*(1+T) := (div_le_self hprod nh).trans hte
  let r := b/sqrt (m:ℝ)
  have hr : 0≤r := div_nonneg hb hp.le
  have eq : u*(a+(2*K*b+K*u)/sqrt (m:ℝ))=u*(a+2*K*r)+K*(T*E/sqrt (m:ℝ)) := by
    rw [←huq]; dsimp [r]; ring
  change u*_≤_
  rw [eq]
  have bound := add_le_add (mul_le_mul_of_nonneg_right hul (show 0≤a+2*K*r by positivity))
    (mul_le_mul_of_nonneg_left hc hk)
  have ab : a+2*K*r+K≤(a+3*K)*(1+r) := by nlinarith [mul_nonneg ha hr,mul_nonneg hk hr]
  nlinarith only [bound,mul_le_mul_of_nonneg_left ab (show 0≤(1+E)*(1+T) by positivity)]

/-- Convert the weighted dissipation of the two-rate gradient field into its
Cartesian squared-velocity budget. The normalization is that of CircleFlowPath. -/
theorem cartesian_budget {m : ℕ} (z : ℝ → State m) {τ T E : ℝ} (hτ : 0<τ) (ht : 0≤T)
    (hs : ∀ p, IntervalIntegrable (fun t => curveVelocity z t p^2) volume 0 T)
    (he : (∫ t in 0..T, kinetic τ (curveVelocity z t)) ≤ E) :
    (∑ p, ∫ t in 0..T, deriv (fun s => z s p) t ^2) ≤ max 1 τ*E := by
  let q (k : Coord m) := ∫ t in 0..T, curveVelocity z t k^2
  have hi (k : Coord m) : IntervalIntegrable (fun t => curveVelocity z t k^2/rate τ k) volume 0 T :=
    (hs k).div_const _
  have hid : (∫ t in 0..T, kinetic τ (curveVelocity z t)) = ∑ k, q k/rate τ k := by
    simp only [kinetic,intervalIntegral.integral_finsetSum (fun k _ => hi k), intervalIntegral.integral_div,q]
  have lower (k : Coord m) : q k ≤ max 1 τ*(q k/rate τ k) := by
    have hpos : 0<rate τ k := by unfold rate; split <;> positivity
    have hle : rate τ k ≤ max 1 τ := by unfold rate;split <;> simp
    have qpos : 0≤q k := intervalIntegral.integral_nonneg ht (fun t _ => sq_nonneg _)
    calc q k = rate τ k*(q k/rate τ k) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right hle (div_nonneg qpos hpos.le)
  change (∑ k, q k) ≤ _
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => lower k)
  rw [←Finset.mul_sum,←hid] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left he (le_max_of_le_left zero_le_one))

theorem mirror_prediction_zero {L : ℕ} (ω : Seed L) (σ : ℝ → ℝ) (x : ℝ×ℝ) :
    prediction σ (mirror ω) x = 0 := by
  unfold prediction
  rw [Fin.sum_univ_add]
  simp only [pre,mirror,Fin.addCases_left,Fin.addCases_right]
  simp

theorem mirror_circle_zero {L : ℕ} (ω : Seed L) (σ : ℝ → ℝ) : circleReadout σ (mirror ω)=0 := by
  simp [circleReadout,mirror_prediction_zero]

/-- An unconditional width-uniform L² estimate for the physical circle readout.
The energy budget E can be taken as max(1,τ) times the deterministic initial loss. -/
theorem gaussian_circle_rms {L : ℕ} (hL : 0<L) {σ : ℝ → ℝ} {K : ℝ}
    (hσ : Differentiable ℝ σ) (hK : ∀ t, |deriv σ t|≤K)
    (z : Seed L → ℝ → State (L+L)) (hinit : ∀ ω, z ω 0=mirror ω)
    {T E : ℝ} (ht : 0≤T) (he : 0≤E)
    (hm : AEStronglyMeasurable (fun ω => circleReadout σ (z ω T)) (seedLaw L))
    (hac : ∀ ω k, AbsolutelyContinuousOnInterval (fun t => z ω t k) 0 T)
    (hs : ∀ ω k, IntervalIntegrable (fun t => deriv (fun t => z ω t k) t^2) volume 0 T)
    (energy : ∀ ω, (∑ k, ∫ t in 0..T, deriv (fun t => z ω t k) t^2)≤E) :
    MemLp (fun ω => circleReadout σ (z ω T)) 2 (seedLaw L) ∧
      sqrt (∫ ω, (circleReadout σ (z ω T))^2 ∂seedLaw L) ≤
        3*(((1+E)*(|σ 0|+3*K))*(1+T)) := by
  have hK0 := (abs_nonneg _).trans (hK 0)
  have hwidth : 0<L+L := by omega
  apply mirror_rms hL hm (by positivity)
  apply ae_of_all
  intro ω
  have h := circle_from_energy hwidth hσ hK (z ω) ht (hac ω) (hs ω) (energy ω)
  rw [hinit,mirror_circle_zero,sub_zero] at h
  have hg := growth_factor hwidth ht he hK0 (abs_nonneg (σ 0)) (sqrt_nonneg (size (mirror ω)))
  apply h.trans (hg.trans_eq ?_)
  simp only [normalizedSize,Nat.cast_add]
  rw [Real.sqrt_div (show 0≤size (mirror ω) from Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- The same definition accommodates neuron-specific globally frozen masks, by taking
the corresponding scalar site feature to be the linear map with the initial gate slope. -/
def siteOutput {m : ℕ} (ε : ℝ) (σ : Fin m → ℝ → ℝ) (x : ℝ×ℝ) (z : State m) :=
  ε*∑ j, z (j,0)*σ j (pre z j x)

def siteJac {m : ℕ} (ε : ℝ) (σ : Fin m → ℝ → ℝ) (x : ℝ×ℝ) (z : State m) : State m :=
  fun p => ε* ![σ p.1 (pre z p.1 x), z (p.1,0)*deriv (σ p.1) (pre z p.1 x)*x.1,
    z (p.1,0)*deriv (σ p.1) (pre z p.1 x)*x.2] p.2

theorem siteOutput_deriv {m : ℕ} {z : ℝ → State m} {t : ℝ} {v : State m}
    (hv : ∀ p, HasDerivAt (fun s => z s p) (v p) t) (ε : ℝ) (x : ℝ×ℝ)
    (σ : Fin m → ℝ → ℝ) (hs : ∀ j, Differentiable ℝ (σ j)) :
    HasDerivAt (fun s => siteOutput ε σ x (z s)) (pair (siteJac ε σ x (z t)) v) t := by
  have term (j : Fin m) : HasDerivAt (fun s => z s (j,0)*σ j (pre (z s) j x))
      (v (j,0)*σ j (pre (z t) j x) +z t (j,0)*(deriv (σ j) (pre (z t) j x)*pre v j x)) t := by
    have hp : HasDerivAt (fun s => pre (z s) j x) (pre v j x) t :=
      ((hv (j,1)).const_mul x.1).add ((hv (j,2)).const_mul x.2)
    exact (hv (j,0)).mul (((hs j _).hasDerivAt).comp t hp)
  apply ((HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => term j)).const_mul ε).congr_deriv
  simp only [pair,Fintype.sum_prod_type,Fin.sum_univ_three,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [siteJac,pre]
  ring

def gridResidual {m N : ℕ} (ε : ℝ) (σ : Fin N → Fin m → ℝ → ℝ) (x : Fin N → ℝ×ℝ)
    (y : Fin N → ℝ) (z : State m) (i : Fin N) := siteOutput ε (σ i) (x i) z-y i

/-- The coordinate equations of the actual finite network imply the uniform-in-time
dissipation budget. Only absolute continuity and a.e. gradient-flow equations are used. -/
theorem physical_energy {m N : ℕ} {τ T : ℝ} (hτ : 0<τ) (ht : 0≤T) (ε : ℝ)
    (σ : Fin N → Fin m → ℝ → ℝ) {K : ℝ≥0} (hc : ∀ i j, ContDiff ℝ 1 (σ i j))
    (hl : ∀ i j, LipschitzWith K (σ i j)) (x : Fin N → ℝ×ℝ) (y : Fin N → ℝ)
    (z : ℝ → State m) (hac : ∀ k, AbsolutelyContinuousOnInterval (fun t => z t k) 0 T)
    (ode : ∀ᵐ t, t ∈ uIcc 0 T → ∀ k, HasDerivAt (fun u => z u k)
      (velocity τ (fun i => siteJac ε (σ i) (x i) (z t)) (gridResidual ε σ x y (z t)) k) t) :
    (∀ k, IntervalIntegrable (fun t => deriv (fun s => z s k) t^2) volume 0 T) ∧
    (∑ k, ∫ t in 0..T, deriv (fun s => z s k) t^2) ≤ max 1 τ*loss (gridResidual ε σ x y (z 0)) := by
  let r t := gridResidual ε σ x y (z t)
  let J t i := siteJac ε (σ i) (x i) (z t)
  let V t := velocity τ (J t) (r t)
  have ac (i : Fin N) : AbsolutelyContinuousOnInterval (fun t => r t i) 0 T := by
    have hout := (CircleFlowPath.acsum Finset.univ _ (fun j _ =>
      (hac (j,0)).fun_mul ((hl i j).comp_absolutelyContinuousOnInterval
        (CircleFlowPath.acpre hac j (x i))))).const_mul ε
    exact hout.fun_sub (show ContDiff ℝ 1 (fun _ : ℝ => y i) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have acloss : AbsolutelyContinuousOnInterval (fun t => loss (r t)) 0 T := by
    apply AbsolutelyContinuousOnInterval.const_mul
    apply CircleFlowPath.acsum
    intro i _
    simpa only [pow_two] using (ac i).fun_mul (ac i)
  have dae : ∀ᵐ t, t ∈ uIcc 0 T → deriv (fun s => loss (r s)) t = -kinetic τ (curveVelocity z t) := by
    filter_upwards [ode] with t h ht'
    have hvel := h ht'
    have hr (i : Fin N) : HasDerivAt (fun s => r s i) (pair (J t i) (V t)) t :=
      (siteOutput_deriv hvel ε (x i) (σ i) (fun j => (hc i j).differentiable_one)).sub_const _
    have eq : curveVelocity z t=V t := funext (fun k => (hvel k).deriv)
    have hsum := (HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => (hr i).pow 2).const_mul (1/(2*(N:ℝ)))
    change deriv (fun s => (1/(2*(N:ℝ)))*∑ i, (r s i)^2) t = _
    simp only [Pi.pow_apply] at hsum
    rw [hsum.deriv,eq,←weighted_descent τ hτ (J t) (r t),adjoint]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring
  have derivint : (∫ t in 0..T, -kinetic τ (curveVelocity z t)) = loss (r T)-loss (r 0) := by
    rw [←acloss.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [dae] with t h ht' using (h (uIoc_subset_uIcc ht')).symm
  have hsq (k : Coord m) : IntervalIntegrable (fun t => curveVelocity z t k^2) volume 0 T := by
    have cv (p : Coord m) := (hac p).continuousOn
    have cr (i : Fin N) := (ac i).continuousOn
    have cd (i : Fin N) (j : Fin m) : Continuous (deriv (σ i j)) := (hc i j).continuous_deriv_one
    have cj (i : Fin N) : ContinuousOn (fun t => J t i k) (uIcc 0 T) := by
      rcases k with ⟨j,k⟩
      have hp := (CircleFlowPath.acpre hac j (x i)).continuousOn
      have hsig := (hc i j).continuous.comp_continuousOn hp
      have hder := (cd i j).comp_continuousOn hp
      fin_cases k <;> simp [J,siteJac]
      · exact continuousOn_const.mul hsig
      · exact continuousOn_const.mul (((cv (j,0)).mul hder).mul continuousOn_const)
      · exact continuousOn_const.mul (((cv (j,0)).mul hder).mul continuousOn_const)
    have cvel : ContinuousOn (fun t => (V t k)^2) (uIcc 0 T) := by
      dsimp only [V,velocity,gradient]
      fun_prop (disch := first | apply cr | apply cj)
    apply (intervalIntegrable_congr_ae ?_).mp cvel.intervalIntegrable
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ode] with t h ht'
    rw [curveVelocity,(h (uIoc_subset_uIcc ht') k).deriv]
  have hx : 0≤loss (r T) := by unfold loss; positivity
  rw [intervalIntegral.integral_neg] at derivint
  exact ⟨hsq, cartesian_budget z hτ ht hsq (show (∫ t in 0..T, kinetic τ (curveVelocity z t))≤loss (r 0) by linarith)⟩

/-- A Gaussian mirrored network satisfying the physical coordinate gradient-flow ODE at
a fixed hidden-coordinate rate. No inverse empirical eigenvalue or closeness event enters. -/
theorem physical_gaussian_circle_rms {L N : ℕ} (hL : 0<L) {τ T : ℝ} (hτ : 0<τ) (ht : 0≤T)
    (σ : ℝ → ℝ) (hc : ContDiff ℝ 1 σ) {K : ℝ} (hK : ∀ t, |deriv σ t|≤K)
    (x : Fin N → ℝ×ℝ) (y : Fin N → ℝ)
    (z : Seed L → ℝ → State (L+L)) (hinit : ∀ ω, z ω 0=mirror ω)
    (hm : AEStronglyMeasurable (fun ω => circleReadout σ (z ω T)) (seedLaw L))
    (hac : ∀ ω k, AbsolutelyContinuousOnInterval (fun t => z ω t k) 0 T)
    (ode : ∀ ω, ∀ᵐ t, t ∈ uIcc 0 T → ∀ k, HasDerivAt (fun u => z ω u k)
      (velocity τ (fun i => siteJac (1/sqrt (L+L:ℝ)) (fun _ => σ) (x i) (z ω t))
        (gridResidual (1/sqrt (L+L:ℝ)) (fun _ _ => σ) x y (z ω t)) k) t) :
    MemLp (fun ω => circleReadout σ (z ω T)) 2 (seedLaw L) ∧
    sqrt (∫ ω, (circleReadout σ (z ω T))^2 ∂seedLaw L) ≤
      3*(((1+max 1 τ*loss y)*(|σ 0|+3*K))*(1+T)) := by
  have hkn := (abs_nonneg _).trans (hK 0)
  have lip : LipschitzWith K.toNNReal σ := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Real.dist_eq, Real.norm_eq_abs,Real.coe_toNNReal K hkn] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun u _ => hc.differentiable_one u)
        (fun u _ => (Real.norm_eq_abs _).trans_le (hK u)) (mem_univ b) (mem_univ a)
  have ly : 0 ≤ loss y := by unfold loss;positivity
  have en (ω : Seed L) := physical_energy hτ ht (1/sqrt (L+L:ℝ))
      (fun (_:Fin N) (_:Fin (L+L)) => σ) (fun _ _ => hc) (fun _ _ => lip) x y (z ω) (hac ω) (ode ω)
  apply gaussian_circle_rms hL hc.differentiable_one hK z hinit ht
    (mul_nonneg (le_max_of_le_left zero_le_one) ly) hm hac (fun ω => (en ω).1)
  intro ω
  have init (i : Fin N) : gridResidual (1/sqrt (L+L:ℝ)) (fun _ _ => σ) x y (z ω 0) i = -y i := by
    have hf := mirror_prediction_zero ω σ (x i)
    rw [gridResidual,siteOutput,hinit]
    unfold prediction at hf
    rw [Nat.cast_add,div_eq_inv_mul] at hf
    simp [one_div,hf]
  have le := (en ω).2
  unfold loss at le ⊢
  simpa only [init,neg_sq] using le

/-- Circle prediction of the all-input frozen-gate model, keeping the original
initial hemisphere for each neuron throughout training. -/
def frozenReadout {m : ℕ} (z₀ z : State m) :=
  (∫ t in 0..2*π,
    (∑ j, z (j,0)*(if 0<pre z₀ j (cos t,sin t) then pre z j (cos t,sin t) else 0))/sqrt (m:ℝ))/(2*π)

/-- All-seed endpoint domination for globally frozen readouts. This only requires the
Cartesian parameter bound, so trajectories with positive terminal training loss are included. -/
theorem frozenReadout_bound {m : ℕ} (z₀ z : State m) :
    |frozenReadout z₀ z|≤size z/sqrt (m:ℝ) := by
  let φ t (j : Fin m) := z (j,0)*(if 0<pre z₀ j (cos t,sin t) then pre z j (cos t,sin t) else 0)
  have node (t : ℝ) (j : Fin m) : |φ t j|≤(length z j)^2 := by
    unfold φ
    split
    · rw [abs_mul,pow_two]
      exact mul_le_mul (readout_bound _ _) (pre_bound _ _ _ (by simp [UnitInput]))
        (abs_nonneg _) (sqrt_nonneg _)
    · simp [sq_nonneg]
  have point (t : ℝ) : ‖(∑ j, φ t j)/sqrt (m:ℝ)‖ ≤ size z/sqrt (m:ℝ) := by
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun j _ => node t j))) (sqrt_nonneg _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π) (fun t _ => point t)
  rw [sub_zero,abs_of_pos (by positivity : (0:ℝ)<2*π),Real.norm_eq_abs] at h
  unfold frozenReadout
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2*π),div_le_iff₀ (by positivity)]
  exact h

end CircleFiniteWidth.SmoothEnergy
