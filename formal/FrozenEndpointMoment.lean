module
public import SmoothBiasRms
public import MirroredMoments
public import SmoothReadout
public import StrataEndpoint
public import SmoothPathsExistence
public import SmoothNetworkExistence
public import StrataPalette
import all CircleFlowPath
import all SmoothNetworkExistence
import all SmoothReadout
import all SmoothEnergy
import Mathlib.Tactic

/-! All-seed Gaussian moments for the Cartesian endpoints of the actual
frozen-gate network. The two readouts can share the same initial sample. -/
@[expose] public section
noncomputable section
open Set MeasureTheory MirrorParity CircleFlowPath Filter
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.MirroredMoments
open CircleFiniteWidth.SmoothReadout
open scoped Topology
namespace CircleFiniteWidth.FrozenEndpointMoment

variable {L : ℕ}

abbrev mirrorState (z : Fin L → Param) := SmoothEnergy.mirror ((sampleEquiv L).symm z)

theorem mirror_le_max (z : Fin L → Param) (j : Fin L) (hj : ∀ i, ‖z i‖ ≤ ‖z j‖) :
    ‖mirrorState z‖ ≤ ‖z j‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro ⟨k,c⟩
  let ω := (sampleEquiv L).symm z
  have atom (i : Fin L) : (ω (i,0),ω (i,1),ω (i,2))=z i := by
    rw [←sampleEquiv_apply]; exact congrFun ((sampleEquiv L).apply_symm_apply z) i
  have coord (i : Fin L) (c : Fin 3) : ‖ω (i,c)‖≤‖z j‖ := by
    apply le_trans _ (hj i)
    rw [←atom i]
    change _ ≤ max ‖ω (i,0)‖ (max ‖ω (i,1)‖ ‖ω (i,2)‖)
    fin_cases c
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simpa [mirrorState,SmoothEnergy.mirror,ω] using coord i c
  · simp only [mirrorState,SmoothEnergy.mirror,Fin.addCases_right]
    split <;> simpa only [norm_neg] using coord i c

/-- One power of width is available for the loose maximum-over-pairs estimate.
All Gaussian constants are single-pair moments. -/
theorem mirrored_polynomial_rms {F : (Fin L → Param) → ℝ} (hL : 0<L) (k : ℕ)
    (B : ℝ) (hB : 0≤B) (hm : AEStronglyMeasurable F (samples gaussianParam L))
    (hb : ∀ z,|F z| ≤ B*(1+(L+L:ℝ)+‖mirrorState z‖)^k) :
    MemLp F 2 (samples gaussianParam L) ∧
      Real.sqrt (∫ z, (F z)^2 ∂samples gaussianParam L) ≤
        (B*4^k*Real.sqrt (∫ p,weight p^(2*k) ∂gaussianParam))*(L:ℝ)^(k+1) := by
  let μ := samples gaussianParam L
  let A := B*4^k*(L:ℝ)^(k+1)
  let : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have hl : (1:ℝ)≤L := by exact_mod_cast hL
  have hlp : 0<(L:ℝ) := by exact_mod_cast hL
  have a0 : 0≤A := by dsimp [A]; positivity
  have nneg (z : Fin L → Param) : 0 ≤ moment (2*k) z := by unfold moment weight; positivity
  have dom (z : Fin L → Param) : (F z)^2 ≤ A^2*moment (2*k) z := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖) Finset.univ_nonempty
    have hz := mirror_le_max z j (fun i => hj i (Finset.mem_univ i))
    have w1 := weight_one_le (z j)
    have base : 1+(L+L:ℝ)+‖mirrorState z‖ ≤ 4*(L:ℝ)*weight (z j) := by
      unfold weight at *
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (norm_nonneg (z j)), norm_nonneg (z j)]
    have b := (hb z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) base k) hB)
    have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr b
    rw [sq_abs] at hh
    have sing : weight (z j)^(2*k) ≤ (L:ℝ)*moment (2*k) z := by
      unfold moment
      rw [mul_div_cancel₀ _ hlp.ne']
      exact Finset.single_le_sum (fun i _ => pow_nonneg (zero_le_one.trans (weight_one_le _)) _) (Finset.mem_univ j)
    have sk : weight (z j)^(2*k) ≤ (L:ℝ)^2*moment (2*k) z :=
      sing.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hlp.le (sub_nonneg.mpr hl)]) (nneg z))
    calc _ ≤ _ := hh
         _ = (B*4^k*(L:ℝ)^k)^2*weight (z j)^(2*k) := by
           rw [Nat.mul_comm 2 k,pow_mul]; ring
         _ ≤ (B*4^k*(L:ℝ)^k)^2*((L:ℝ)^2*moment (2*k) z) :=
           mul_le_mul_of_nonneg_left sk (sq_nonneg _)
         _ = _ := by unfold A; rw [pow_succ]; ring
  have hI := (moment_integrable L (2*k)).const_mul (A^2)
  have fi : Integrable (fun z => (F z)^2) μ := hI.mono' (hm.pow 2)
    (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (F z))] using dom z))
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr fi,?_⟩
  have est := integral_mono fi hI dom
  dsimp only [μ] at est
  rw [integral_const_mul,moment_mean hL] at est
  have ss := Real.sqrt_le_sqrt est
  rw [Real.sqrt_mul (sq_nonneg A),Real.sqrt_sq a0] at ss
  exact ss.trans_eq (by dsimp [A]; ring)

open CircleStrataDynamics CircleStrataPalette
open SmoothNetworkExistence

/-- Exact Jacobian and residual match for frozen linear sites and the physical
initial-mask rows. These equalities hold also when an initial projection is zero. -/
theorem field_eq_bilinear {N m : ℕ} (τ c : ℝ) (y : Fin N → ℝ) (s z : State m) :
    SmoothNetworkExistence.field τ c (linearSite (mask (circleInput N) s)) (circleInput N) y z =
      velocity τ (fun i => bilRow c (fun j => physicalMask s j i) z)
        (bilResidual c (physicalMask s) y z) := by
  have eq (i : Fin N) (j : Fin m) :
      linearSite (mask (circleInput N) s) i j (pre z j (circleInput N i)) =
      CircleStrataDynamics.dot (physicalMask s j i) (hidden z j) := by
    by_cases h : 0<pre s j (circleInput N i) <;> simp [linearSite,mask,physicalMask,h,dot_hidden]
    simp [pre]
  have jr (i : Fin N) : SmoothEnergy.siteJac c (linearSite (mask (circleInput N) s) i)
      (circleInput N i) z=bilRow c (fun j => physicalMask s j i) z := by
    funext p
    rcases p with ⟨j,k⟩
    fin_cases k
    · simp [SmoothEnergy.siteJac,bilRow,eq]
    all_goals
      have fn : linearSite (mask (circleInput N) s) i j =
          if 0<pre s j (circleInput N i) then id else (fun _ : ℝ => (0:ℝ)) := by
        funext u
        by_cases h : 0<pre s j (circleInput N i) <;> simp [linearSite,mask,h]
      by_cases h : 0<pre s j (circleInput N i) <;>
        simp [SmoothEnergy.siteJac,bilRow,fn,physicalMask,h]
  unfold SmoothNetworkExistence.field
  simp_rw [jr]
  congr 1
  funext i
  simp [SmoothEnergy.gridResidual,bilResidual,SmoothEnergy.siteOutput,bilOutput,eq]

theorem circle_frozen_eq {m : ℕ} (s z : State m) :
    CircleStrataPalette.circleReadout (widthScale m) (some s) z=SmoothEnergy.frozenReadout s z :=
  circleReadout_frozen_interval s z

theorem physical_readout_limit {N : ℕ} (y : Fin N → ℝ) (hn : 0<N) {τ : ℝ} (hτ : 0<τ) :
    ∃ B : ℝ, 0<B ∧ ∀ m : ℕ, 0 < m → ∀ z : ℝ → State m,
      (∀ T,0≤T → IsFrozenFlow (physicalMask (N:=N) (z 0)) y (widthScale m) τ T z) →
      ∃ u : ℝ, Tendsto (fun t => SmoothEnergy.frozenReadout (z 0) (z t)) atTop (𝓝 u) ∧
        |u| ≤ B*(1+(m:ℝ)+‖z 0‖)^37 := by
  obtain ⟨B,hB,H⟩ := CircleStrataEndpoint.frozen_physical_endpoint y hn hτ
  refine ⟨B,hB,fun m hm z hz => ?_⟩
  obtain ⟨e,_,_,h⟩ := (H m hm z hz).parameters
  have b := h (some (z 0))
  simp_rw [circle_frozen_eq] at b
  exact ⟨_,b⟩

open SmoothPathsExistence SmoothStaticAtom SmoothKernelMotion SmoothGoodDynamics

theorem canonical_frozen_flow {N : ℕ} {τ T : ℝ} (hτ : 0<τ) (hT : 0≤T)
    (z : Fin L → Param) (y : Fin N → ℝ) :
    IsFrozenFlow (physicalMask (N:=N) (state .frozen τ z y 0)) y (widthScale (L+L))
      τ T (state .frozen τ z y) := by
  obtain ⟨hac,hv⟩ := state_coordinate_data .frozen hτ z y hT
  refine ⟨hac,?_⟩
  have eps : kick L=widthScale (L+L) := by simp [kick,widthScale,two_mul]
  rw [state_init .frozen hτ]
  have fixed (s : State (L+L)) : odeField .frozen τ z y s =
      velocity τ (fun i => bilRow (widthScale (L+L)) (fun j => physicalMask (initial z) j i) s)
        (bilResidual (widthScale (L+L)) (physicalMask (initial z)) y s) := by
    unfold odeField
    rw [frozen_acts,eps]
    exact field_eq_bilinear τ _ y _ s
  simpa only [fixed] using hv

open SmoothBias

/-- Full frozen circle integral at every finite nonnegative observation time,
for any physical branch family. -/
theorem frozen_observed_physical {N : ℕ} {y : Fin N → ℝ} {P Q : Branch L}
    (h : Physical .frozen y P Q) (q : Bool) (z : Sample L) {t : ℝ} (ht : 0≤t) :
    observed .frozen P Q z q (some t) =
      SmoothEnergy.frozenReadout (state .frozen (SmoothBias.rate q) z y 0)
        (state .frozen (SmoothBias.rate q) z y t) :=
  (SmoothBiasRms.observed_canonical h q z t ht).trans (SmoothBiasRms.frozen_canonical y q t z)

set_option maxHeartbeats 2000000 in
theorem finite_measurable {N : ℕ} {y : Fin N → ℝ} {P Q : Branch L}
    (h : Physical .frozen y P Q) (q : Bool) {t : ℝ} (ht : 0≤t) :
    Measurable (fun z => observed .frozen P Q z q (some t)) := by
  rw [show (fun z => observed .frozen P Q z q (some t)) =
    (fun z => SmoothEnergy.frozenReadout (state .frozen (SmoothBias.rate q) z y 0)
      (state .frozen (SmoothBias.rate q) z y t)) from funext (fun z => frozen_observed_physical h q z ht)]
  have m0 := state_measurable (L:=L) .frozen (SmoothBias.rate_pos q) y 0 le_rfl
  have mt := state_measurable (L:=L) .frozen (SmoothBias.rate_pos q) y t ht
  exact (SmoothNetworkExistence.measurable_frozenReadout (m:=L+L)).comp (m0.prodMk mt)

/-- At every seed, including exceptional initializations, the value defined by
limUnder is a genuine limit. The bound is uniform in the mirrored width. -/
theorem single_endpoint {N : ℕ} (hn : 0<N) (y : Fin N → ℝ) (q : Bool) :
    ∃ B : ℝ, 0<B ∧ ∀ L : ℕ, 0<L → ∀ (P Q : Branch L), Physical .frozen y P Q →
      ∀ z, Tendsto (fun t : ℝ => observed .frozen P Q z q (some t)) atTop
        (𝓝 (observed .frozen P Q z q none)) ∧
      |observed .frozen P Q z q none| ≤ B*(1+(L+L:ℝ)+‖mirrorState z‖)^37 := by
  obtain ⟨B,hB,H⟩ := physical_readout_limit y hn (SmoothBias.rate_pos q)
  refine ⟨B,hB,fun L hL P Q hp z => ?_⟩
  let Z := state .frozen (SmoothBias.rate q) z y
  obtain ⟨u,lim,bound⟩ := H (L+L) (by omega) Z
    (fun _ ht => canonical_frozen_flow (SmoothBias.rate_pos q) ht z y)
  have eq : (fun t : ℝ => SmoothEnergy.frozenReadout (Z 0) (Z t)) =ᶠ[atTop]
      (fun t : ℝ => observed .frozen P Q z q (some t)) :=
    (eventually_ge_atTop (0:ℝ)).mono fun t ht => (frozen_observed_physical hp q z ht).symm
  have tend := lim.congr' eq
  have oid : observed .frozen P Q z q none=u := tend.limUnder_eq
  rw [oid]
  refine ⟨tend,?_⟩
  simpa only [Z,state_init .frozen (SmoothBias.rate_pos q),initial,Nat.cast_add] using bound

theorem endpoint_measurable {N : ℕ} (hn : 0<N) (hL : 0<L) {y : Fin N → ℝ} {P Q : Branch L}
    (h : Physical .frozen y P Q) (q : Bool) : Measurable (fun z => observed .frozen P Q z q none) := by
  have lim := (single_endpoint hn y q).choose_spec.2 L hL P Q h
  apply measurable_of_tendsto_metrizable
    (f:=fun (n : ℕ) z => observed .frozen P Q z q (some (n:ℝ)))
    (fun n => finite_measurable h q (Nat.cast_nonneg n))
  exact tendsto_pi_nhds.mpr fun z => (lim z).1.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

set_option maxHeartbeats 1000000 in
/-- The true signed two-rate contrast, centered at its fixed population
reference, has polynomial RMS under the actual independent Gaussian pair
law, without restricting the sample space. -/
theorem endpoint_contrast_rms {N : ℕ} (hn : 0<N) (y : Fin N → ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ L : ℕ, 0<L → ∀ P Q : Branch L, Physical .frozen y P Q →
      let D := fun z => contrast N .frozen P Q none z-reference .frozen y none
      MemLp D 2 (samples gaussianParam L) ∧
        Real.sqrt (∫ z, (D z)^2 ∂samples gaussianParam L) ≤ K*(L:ℝ)^38 := by
  obtain ⟨B,hB,H⟩ := single_endpoint hn y false
  obtain ⟨C,hC,J⟩ := single_endpoint hn y true
  let R := reference .frozen y none
  let A := (N:ℝ)^2*(B+C)+|R|
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A*4^37*Real.sqrt (∫ p,weight p^(2*37) ∂gaussianParam),by positivity,?_⟩
  intro L hL P Q hp
  dsimp only
  apply mirrored_polynomial_rms hL 37 A hA
  · exact (Measurable.sub ((endpoint_measurable hn hL hp false).sub
      (endpoint_measurable hn hL hp true) |>.const_mul ((N:ℝ)^2)) measurable_const).aestronglyMeasurable
  · intro z
    let r := (1+(L+L:ℝ)+‖mirrorState z‖)^37
    have base : (1:ℝ)≤1+(L+L:ℝ)+‖mirrorState z‖ := by
      linarith [norm_nonneg (mirrorState z),show 0≤(L:ℝ) by positivity]
    have hr : 1≤r := one_le_pow₀ base
    have h1 : |observed .frozen P Q z false none|≤B*r := (H L hL P Q hp z).2
    have h2 : |observed .frozen P Q z true none|≤C*r := (J L hL P Q hp z).2
    apply (abs_sub _ _).trans
    unfold contrast paired
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have mm := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) (sq_nonneg (N:ℝ))
    change _≤A*r
    have rr : |R|≤|R| *r := le_mul_of_one_le_right (abs_nonneg _) hr
    apply (add_le_add mm rr).trans_eq
    change (N:ℝ)^2*(B*r+C*r)+|R| *r=((N:ℝ)^2*(B+C)+|R|)*r
    rw [←add_mul B C r,←mul_assoc,←add_mul]

/-- The same estimate in the flattened independent-coordinate Gaussian seed
space. The change of coordinates preserves its exact probability law. -/
theorem endpoint_seed_rms {N : ℕ} (hn : 0<N) (y : Fin N → ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ L : ℕ, 0<L → ∀ P Q : Branch L, Physical .frozen y P Q →
      let D := fun z => contrast N .frozen P Q none z-reference .frozen y none
      MemLp (fun ω => D (sampleEquiv L ω)) 2 (CircleEscapeBridge.seedLaw L) ∧
      Real.sqrt (∫ ω, (D (sampleEquiv L ω))^2 ∂CircleEscapeBridge.seedLaw L) ≤ K*(L:ℝ)^38 := by
  obtain ⟨K,hK,H⟩ := endpoint_contrast_rms hn y
  refine ⟨K,hK,fun L hL P Q hp => ?_⟩
  let D := fun z => contrast N .frozen P Q none z-reference .frozen y none
  obtain ⟨mem,bound⟩ := H L hL P Q hp
  have mp := sampleEquiv_law L
  exact ⟨mem.comp_measurePreserving mp, by
    change Real.sqrt (∫ ω, (D (sampleEquiv L ω))^2 ∂CircleEscapeBridge.seedLaw L) ≤ _
    rw [mp.integral_comp' (fun z => (D z)^2)]
    exact bound⟩

end CircleFiniteWidth.FrozenEndpointMoment
