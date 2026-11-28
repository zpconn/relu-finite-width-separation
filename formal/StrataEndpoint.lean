module

public import StrataDynamics
public import StrataLength
public import StrataPalette
import all CircleFlowPath
import Mathlib.Tactic

/-! Fixed-grid finite length and convergence of actual live and frozen trajectories.
The loss levels and all geometric constants are fixed by the training data. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open CircleFlowPath CircleStrataDynamics CircleStrataGap CircleStrataProjection
open scoped Topology
namespace CircleStrataEndpoint

variable {G : Type*} [Fintype G] {N m : ℕ}

def radius (m : ℕ) (z : State m) : ℝ := 1 + m + ‖z‖

theorem radius_one (m : ℕ) (z : State m) : 1 ≤ radius m z := by
  dsimp [radius]
  linarith [(show (0:ℝ) ≤ m by positivity),norm_nonneg z]

theorem kin_nonneg (z : State m) : 0 ≤ kinetic 1 z := by
  simp [kinetic,rate]
  positivity

theorem speed_sq_kinetic (z : State m) : speed z ^ 2 = kinetic 1 z :=
  Real.sq_sqrt (kin_nonneg z)

theorem measurable_speed (z : ℝ → State m) :
    Measurable (fun t => speed (curveVelocity z t)) := by
  unfold speed kinetic curveVelocity
  apply Real.continuous_sqrt.measurable.comp
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_deriv (fun t => z t i)).pow_const 2).div_const _

theorem coord_le_speed (z : State m) (p : Fin m × Fin 3) : |z p| ≤ speed z := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (kin_nonneg z)]
  simp [kinetic,rate]
  exact Finset.single_le_sum (fun q _ => sq_nonneg (z q)) (Finset.mem_univ p)

theorem physical_loss (r : Fin N → ℝ) :
    loss r = ‖(WithLp.toLp 2 r : Vec N)‖ ^ 2 / (2*N) := by
  simp [loss,EuclideanSpace.real_norm_sq_eq]
  ring

/-- Endpoint in the network's full parameter space. Finite Euclidean speed
controls every coordinate, even at stratum transitions. -/
theorem converges_of_length (z : ℝ → State m)
    (ac : ∀ T, 0 ≤ T → ∀ p, AbsolutelyContinuousOnInterval (fun t => z t p) 0 T)
    (hl : IntegrableOn (fun t => speed (curveVelocity z t)) (Ioi 0)) :
    ∃ e : State m, Tendsto z atTop (𝓝 e) ∧
      ‖e-z 0‖ ≤ ∫ t in Ioi 0, speed (curveVelocity z t) := by
  classical
  have heach (p : Fin m × Fin 3) : ∃ e : ℝ, Tendsto (fun t => z t p) atTop (𝓝 e) ∧
      ‖e-z 0 p‖ ≤ ∫ t in Ioi 0, speed (curveVelocity z t) := by
    apply CircleStrataLength.endpoint_of_speed (V := fun t => curveVelocity z t p)
      (fun T hT => ac T hT p) hl
    have ha : ∀ᵐ t, ∀ k : ℕ, t∈uIcc (0:ℝ) k → DifferentiableAt ℝ (fun s => z s p) t :=
      ae_all_iff.mpr fun k => (ac _ (Nat.cast_nonneg k) p).ae_differentiableAt
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ha] with t ht low
    obtain ⟨k,hk⟩ := exists_nat_ge t
    have hm : t ∈ uIcc (0:ℝ) k := by rw [uIcc_of_le (Nat.cast_nonneg _)]; exact ⟨low.le,hk⟩
    exact ⟨(ht k hm).hasDerivAt,coord_le_speed _ _⟩
  choose e tend dis using heach
  refine ⟨e,tendsto_pi_nhds.mpr tend,?_⟩
  have hpos : 0 ≤ ∫ t in Ioi (0:ℝ), speed (curveVelocity z t) :=
    integral_nonneg fun _ => Real.sqrt_nonneg _
  exact (pi_norm_le_iff_of_nonneg hpos).mpr dis

/-- Width dependent inputs are just D, M, and the initial loss. -/
def lengthBound {B : G → Vec 2 →L[ℝ] Vec N} {y : Vec N} (geo : Geometry B y)
    (D M n ℓ : ℝ) : ℝ :=
  ℓ / cutoffRoot geo D M ^ 4 +
    gradientFactor geo D M n * ((levels B y n).card*(ℓ + 2/(1-lossPower (Fintype.card G))))

/-- Assemble the integrated gradient estimate using the real curve, exact
dissipation, and the instantaneous grouped equations on every finite horizon. -/
theorem integrated {B : G → Vec 2 →L[ℝ] Vec N} {y : Fin N → ℝ}
    (geo : Geometry B (WithLp.toLp 2 y)) {z : ℝ → State m} {r : ℝ → Fin N → ℝ}
    {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hN : 0 < N)
    (hac : ∀ T, 0≤T → AbsolutelyContinuousOnInterval (fun t => loss (r t)) 0 T)
    (diss : ∀ T, 0≤T → ∀ᵐ t, t∈uIcc 0 T →
      HasDerivAt (fun s => loss (r s)) (-kinetic 1 (curveVelocity z t)) t)
    (groups : ∀ T, 0≤T → ∀ᵐ t, t∈uIcc 0 T →
      ∃ (f : G → Vec N) (a : G → ℝ), WithLp.toLp 2 (r t) + WithLp.toLp 2 y = ∑ g, f g ∧
        GroupBounds B f a (WithLp.toLp 2 (r t)) D M N (speed (curveVelocity z t))) :
    IntegrableOn (fun t => speed (curveVelocity z t)) (Ioi 0) ∧
      (∫ t in Ioi 0, speed (curveVelocity z t)) ≤ lengthBound geo D M N (loss (r 0)) := by
  classical
  let v := fun t => speed (curveVelocity z t)
  let C := levels B (WithLp.toLp 2 y) N
  have hq := lossPower_mem_Ioo (Fintype.card G)
  have hδ := (cutoffRoot_bounds geo hD hM).1
  have hgrad : 0 < gradientFactor geo D M N := by
    have hf := geo.frame_pos
    have hs := geo.separation_pos
    dsimp [gradientFactor]
    positivity
  have hn : 1 ≤ 2*(N:ℝ) := by
    have h : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    linarith
  apply CircleStrataLength.total_of_parts (v:=v) (ae_of_all _ (fun t => Real.sqrt_nonneg _))
  intro T hT
  have hh := CircleStrataLength.small_speed_length (a:=0) (b:=T) (lo:=0) (hi:=loss (r 0))
    (v:=v) (D:=fun t => kinetic 1 (curveVelocity z t)) C hT hq.1.le hq.2 hgrad
    (pow_pos hδ 4) (hac T hT) (show 0 ≤ loss (r T) by unfold loss; positivity) le_rfl
    (measurable_speed z).aestronglyMeasurable
  apply And.imp_right (fun h => by simpa [lengthBound,C,v,speed] using h) (hh ?_)
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [diss T hT,groups T hT] with t hd hg ht
  have hm : t∈uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨ht.1.le,ht.2⟩
  obtain ⟨f,a,hr,hb⟩ := hg hm
  refine ⟨hd hm,Real.sqrt_nonneg _,(speed_sq_kinetic _).le,fun vpos vsmall => ?_⟩
  obtain ⟨c,hc,hv⟩ := small_speed_level geo hb hD hM hn (eq_sub_of_add_eq hr) vpos vsmall
  exact ⟨c,hc,by rwa [physical_loss]⟩

/-- The integrated bound is a polynomial in the initial size. The numerical
exponent eighteen is deliberately conservative and independent of width. -/
theorem lengthBound_scale {B : G → Vec 2 →L[ℝ] Vec N} {y : Vec N} (geo : Geometry B y)
    {D M d b n ℓ l R : ℝ} (hD : 0≤D) (hM : 0≤M) (hd : 0≤d) (hb : 0≤b)
    (hn : 0≤n) (hℓ : 0≤ℓ) (hl : 0≤l) (hR : 1≤R)
    (hDr : D≤d*R^2) (hMr : M≤b*R^2) (hL : ℓ≤l*R^6) :
    lengthBound geo D M n ℓ ≤ lengthBound geo d b n l * R^18 := by
  have hδ := (cutoffRoot_bounds geo hd hb).1
  have hδ' := (cutoffRoot_bounds geo hD hM).1
  have hK := geo.frame_pos
  have hγ := geo.separation_pos
  have hQ : 0 ≤ gradientFactor geo d b n := by dsimp [gradientFactor]; positivity
  have hq := lossPower_mem_Ioo (Fintype.card G)
  let C : ℝ := (levels B y n).card
  let U := 2/(1-lossPower (Fintype.card G))
  have hu : 0≤U := by dsimp [U]; exact div_nonneg (by norm_num) (sub_nonneg.mpr hq.2.le)
  have hc : 0≤C := Nat.cast_nonneg _
  have rr : 1 ≤ R^2 := one_le_pow₀ hR
  have r6 : 1 ≤ R^6 := one_le_pow₀ hR
  have rg := gradientFactor_scale geo hD hM hd hb hn rr hDr hMr
  have rc := cutoff_inverse_scale geo hD hM rr hDr hMr
  have lpart : ℓ+U ≤ (l+U)*R^6 := by linarith [mul_le_mul_of_nonneg_left r6 hu]
  have loss0 : ℓ*(cutoffRoot geo D M ^ 4)⁻¹ ≤ (l*(cutoffRoot geo d b ^ 4)⁻¹)*R^18 := calc
    _ ≤ (l*R^6)*((cutoffRoot geo d b ^ 4)⁻¹*(R^2)^4) :=
      mul_le_mul hL rc (by positivity) (by positivity)
    _ = (l*(cutoffRoot geo d b ^ 4)⁻¹)*R^14 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) (by positivity)
  have loss1 : gradientFactor geo D M n * (C*(ℓ+U)) ≤
      (gradientFactor geo d b n * (C*(l+U)))*R^18 := calc
    _ ≤ (gradientFactor geo d b n*(R^2)^6)*(C*((l+U)*R^6)) :=
      mul_le_mul rg (mul_le_mul_of_nonneg_left lpart hc) (by positivity) (by positivity)
    _ = _ := by ring
  dsimp only [lengthBound]
  rw [div_eq_mul_inv,div_eq_mul_inv l]
  change _ + gradientFactor geo D M n*(C*(ℓ+U)) ≤ (_ + gradientFactor geo d b n*(C*(l+U)))*_
  linarith

theorem kinetic_le_width (z : State m) : kinetic 1 z ≤ 3*m*‖z‖^2 := by
  simp only [kinetic,rate,ite_self,div_one]
  calc
    _ ≤ ∑ _ : Fin m × Fin 3, ‖z‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (z i)) (norm_nonneg z)).mpr (norm_le_pi_norm z i)
    _ = _ := by simp [mul_comm]

theorem physical_constants {B : G → Vec 2 →L[ℝ] Vec N} (z : State m) :
    (N:ℝ)*Real.sqrt m ≤ N * radius m z ^ 2 ∧
    mapCap B * Real.sqrt (1+kinetic 1 z) ≤ (2*mapCap B) * radius m z ^ 2 := by
  let R := radius m z
  have rr : 1≤R := radius_one m z
  have hm : (m:ℝ)≤R := by dsimp [R,radius]; linarith [norm_nonneg z]
  have hz : ‖z‖≤R := by dsimp [R,radius]; linarith [(show (0:ℝ)≤m by positivity)]
  have r2 : R ≤ R^2 := by simpa using pow_le_pow_right₀ rr (by decide : 1≤2)
  have r3 : R^3 ≤ R^4 := pow_le_pow_right₀ rr (by decide)
  have hk : kinetic 1 z ≤ 3*R^3 := calc
    _ ≤ 3*m*‖z‖^2 := kinetic_le_width z
    _ ≤ 3*R*R^2 := by gcongr
    _ = _ := by ring
  have h1 : Real.sqrt (m:ℝ) ≤ R^2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨sq_nonneg _,by nlinarith [pow_le_pow_right₀ rr (by decide : 1≤4)]⟩
  have h2 : Real.sqrt (1+kinetic 1 z) ≤ 2*R^2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith [one_le_pow₀ (n:=4) rr]⟩
  have hcap : 0≤mapCap B := by dsimp [mapCap]; positivity
  exact ⟨mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _), by
    have h := mul_le_mul_of_nonneg_left h2 hcap
    change _ ≤ (2*mapCap B)*R^2
    linarith⟩

theorem widthScale_le_one (hm : 0<m) : |widthScale m| ≤ 1 := by
  have hm' : 1≤(m:ℝ) := by exact_mod_cast hm
  have hs : 1 ≤ Real.sqrt (m:ℝ) := by simpa using Real.sqrt_le_sqrt hm'
  have hh : 0 < Real.sqrt (m:ℝ) := by linarith
  rw [widthScale,abs_of_pos (one_div_pos.mpr hh)]
  exact (one_div_le_one_div_of_le zero_lt_one hs).trans_eq (by norm_num)

theorem hidden_norm_le (z : State m) (j : Fin m) :
    ‖planeVec (hidden z j)‖ ≤ 2*‖z‖ := by
  have hx := norm_le_pi_norm z (j,1)
  have hy := norm_le_pi_norm z (j,2)
  have hx2 := (sq_le_sq₀ (norm_nonneg (z (j,1))) (norm_nonneg z)).mpr hx
  have hy2 := (sq_le_sq₀ (norm_nonneg (z (j,2))) (norm_nonneg z)).mpr hy
  simp only [Real.norm_eq_abs,sq_abs] at hx2 hy2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simp [EuclideanSpace.real_norm_sq_eq,planeVec,CircleStrataDynamics.hidden,Fin.sum_univ_two]
  nlinarith [sq_nonneg ‖z‖]

theorem mapCap_pos (B : G → Vec 2 →L[ℝ] Vec N) : 0 < mapCap B := by
  dsimp [mapCap]
  positivity

/-- An initial loss bound for any assignment of the finitely many physical
input maps, including assignments determined by the initial state itself. -/
theorem initial_loss_bound [DecidableEq G] (B : G → Vec 2 →L[ℝ] Vec N) (loc : Fin m → G)
    (z : State m) (r y : Fin N → ℝ) (hm : 0<m) (hN : 0<N)
    (hr : WithLp.toLp 2 r + WithLp.toLp 2 y =
      ∑ g, groupOutput (fiber loc g) (widthScale m) (B g) z) :
    loss r ≤ (2*mapCap B+‖(WithLp.toLp 2 y : Vec N)‖)^2 * radius m z ^ 6 := by
  let R := radius m z
  let Y := (WithLp.toLp 2 y : Vec N)
  have rr : 1≤R := radius_one m z
  have hmR : (m:ℝ)≤R := by dsimp [R,radius]; linarith [norm_nonneg z]
  have hzR : ‖z‖≤R := by dsimp [R,radius]; linarith [(show (0:ℝ) ≤ m by positivity)]
  have hpos := mapCap_pos B
  have hop (g : G) : ‖B g‖ ≤ mapCap B := by
    have hle := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => ‖B i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ g)
    dsimp [mapCap]
    linarith
  let o := ∑ j, widthScale m • z (j,0) • B (loc j) (planeVec (hidden z j))
  have heq : WithLp.toLp 2 r = o - Y := by
    apply eq_sub_of_add_eq
    exact hr.trans (sum_groupOutput loc _ B z)
  have hnorm : ‖o‖ ≤ 2*mapCap B*R^3 := calc
    _ ≤ ∑ j, ‖widthScale m • z (j,0) • B (loc j) (planeVec (hidden z j))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, 2*mapCap B*‖z‖^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,norm_smul]
      calc
        _ ≤ 1*(‖z‖*(mapCap B*(2*‖z‖))) := by
          apply mul_le_mul (widthScale_le_one hm) _ (by positivity) zero_le_one
          apply mul_le_mul (norm_le_pi_norm _ _) _ (norm_nonneg _) (norm_nonneg _)
          exact ((B (loc j)).le_opNorm _).trans
            (mul_le_mul (hop _) (hidden_norm_le _ _) (norm_nonneg _) hpos.le)
        _ = _ := by ring
    _ ≤ 2*mapCap B*R^3 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      calc
        _ ≤ R*(2*mapCap B*R^2) := by gcongr
        _ = _ := by ring
  have hres : ‖(WithLp.toLp 2 r : Vec N)‖ ≤ (2*mapCap B+‖Y‖)*R^3 := calc
    _ ≤ ‖o‖+‖Y‖ := heq ▸ norm_sub_le o Y
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) rr) (norm_nonneg Y)]
  have hn : 1 ≤ 2*(N:ℝ) := by
    have hn' : 1≤(N:ℝ) := by exact_mod_cast hN
    linarith
  rw [physical_loss]
  apply (div_le_self (sq_nonneg _) hn).trans
  calc
    _ ≤ ((2*mapCap B+‖Y‖)*R^3)^2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hres
    _ = _ := by change _ = (2*mapCap B+‖Y‖)^2*R^6; ring

/-- Actual Euclidean arclength, a terminal parameter vector, and the
displacement estimate, with one constant for every width and trajectory. -/
structure BoundedPath (z : ℝ → State m) (C : ℝ) : Prop where
  integrable : IntegrableOn (fun t => speed (curveVelocity z t)) (Ioi 0)
  length : (∫ t in Ioi 0, speed (curveVelocity z t)) ≤ C * radius m (z 0)^18
  endpoint : ∃ e : State m, Tendsto z atTop (𝓝 e) ∧
    ‖e-z 0‖ ≤ ∫ t in Ioi 0, speed (curveVelocity z t)

/-- A width-independent fixed-grid constant for the physical length estimate. -/
def pathConstant {B : G → Vec 2 →L[ℝ] Vec N} {y : Vec N} (geo : Geometry B y)
    (l : ℝ) := 1 + |lengthBound geo N (2*mapCap B) N l|

theorem pathConstant_pos {B : G → Vec 2 →L[ℝ] Vec N} {y : Vec N} (geo : Geometry B y)
    (l : ℝ) : 0 < pathConstant geo l := by unfold pathConstant; positivity

/-- This theorem is applied below to the live and frozen networks. Its
instantaneous input is verified by the separate actual-gradient equations. -/
theorem grouped_bounded_path {B : G → Vec 2 →L[ℝ] Vec N} {y : Fin N → ℝ}
    (geo : Geometry B (WithLp.toLp 2 y)) (hN : 0<N) (l : ℝ) {z : ℝ → State m}
    {r : ℝ → Fin N → ℝ} (hl : 0≤l) (hL : loss (r 0) ≤ l * radius m (z 0)^6)
    (ac : ∀ T, 0≤T → ∀ p, AbsolutelyContinuousOnInterval (fun t => z t p) 0 T)
    (hac : ∀ T, 0≤T → AbsolutelyContinuousOnInterval (fun t => loss (r t)) 0 T)
    (diss : ∀ T, 0≤T → ∀ᵐ t, t∈uIcc 0 T →
      HasDerivAt (fun s => loss (r s)) (-kinetic 1 (curveVelocity z t)) t)
    (groups : ∀ T, 0≤T → ∀ᵐ t, t∈uIcc 0 T →
      ∃ (f : G → Vec N) (a : G → ℝ), WithLp.toLp 2 (r t) + WithLp.toLp 2 y = ∑ g, f g ∧
        GroupBounds B f a (WithLp.toLp 2 (r t)) (N*Real.sqrt (m:ℝ))
          (mapCap B*Real.sqrt (1+kinetic 1 (z 0))) N (speed (curveVelocity z t))) :
    BoundedPath z (pathConstant geo l) := by
  have hc := (mapCap_pos B).le
  have hk := kin_nonneg (z 0)
  have hh := integrated geo (by positivity) (by positivity) hN hac diss groups
  have hpoly := physical_constants (B:=B) (z 0)
  have hp := lengthBound_scale geo (by positivity) (by positivity) (Nat.cast_nonneg N)
    (show 0≤2*mapCap B by positivity) (Nat.cast_nonneg N) (show 0≤loss (r 0) by unfold loss; positivity)
    hl (radius_one m _) hpoly.1 hpoly.2 hL
  refine ⟨hh.1,hh.2.trans (hp.trans ?_),converges_of_length z ac hh.1⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold pathConstant
  linarith [le_abs_self (lengthBound geo N (2*mapCap B) N l)]

/-- Arbitrary fixed training rows and target, unit hidden rate. All widths
and all global compatible live Clarke trajectories share the same constant. -/
theorem live_endpoint (x : Fin N → Plane) (y : Fin N → ℝ) (hN : 0<N) :
    ∃ C : ℝ, 0<C ∧ ∀ (m : ℕ), 0<m → ∀ z : ℝ → State m,
      (∀ T, 0≤T → IsFlow x y (widthScale m) 1 T z) → BoundedPath z C := by
  classical
  let B := groupMap x
  obtain ⟨geo⟩ := fixed_geometry B (WithLp.toLp 2 y)
  let l := (2*mapCap B+‖(WithLp.toLp 2 y : Vec N)‖)^2
  refine ⟨pathConstant geo l,pathConstant_pos _ _,?_⟩
  intro m hm z flow
  let r := fun t => residual x y (widthScale m) (z t)
  have h0 : loss (r 0) ≤ l*radius m (z 0)^6 := by
    apply initial_loss_bound B (fun j => pattern x (CircleStrataDynamics.hidden (z 0) j)) _ _ _ hm hN
    apply Eq.trans _ (live_output_vec (widthScale m) x (z 0))
    ext i
    simp [r,CircleFlowPath.residual]
  apply grouped_bounded_path geo hN l (sq_nonneg _) h0 (fun T ht => (flow T ht).ac)
    (fun T ht => loss_ac (flow T ht)) (fun T ht => loss_dissipation (by norm_num) (flow T ht))
  intro T ht
  filter_upwards [live_bounds_ae hm hN (flow T ht)] with t h
  intro a
  exact ⟨_,_,h a⟩

/-- Fixed-mask training on a finite family of rows. Its design may depend on
the width and initialization, including the globally frozen ReLU gates. -/
theorem frozen_endpoint [DecidableEq G] (X : G → Fin N → Plane) (y : Fin N → ℝ) (hN : 0<N) :
    ∃ C : ℝ, 0<C ∧ ∀ (m : ℕ), 0<m → ∀ (loc : Fin m → G) (z : ℝ → State m),
      (∀ T, 0≤T → IsFrozenFlow (fun j => X (loc j)) y (widthScale m) 1 T z) →
        BoundedPath z C := by
  classical
  let B := fun g => rowMap (X g)
  obtain ⟨geo⟩ := fixed_geometry B (WithLp.toLp 2 y)
  let l := (2*mapCap B+‖(WithLp.toLp 2 y : Vec N)‖)^2
  refine ⟨pathConstant geo l,pathConstant_pos _ _,?_⟩
  intro m hm loc z flow
  let r := fun t => bilResidual (widthScale m) (fun j => X (loc j)) y (z t)
  have h0 : loss (r 0) ≤ l*radius m (z 0)^6 := by
    apply initial_loss_bound B loc _ _ _ hm hN
    apply Eq.trans _ (frozen_output_vec loc (widthScale m) X (z 0))
    ext i
    simp [r,bilResidual]
  apply grouped_bounded_path geo hN l (sq_nonneg _) h0 (fun T ht => (flow T ht).ac)
    (fun T ht => frozen_loss_ac (flow T ht)) (fun T ht => frozen_dissipation (by norm_num) (flow T ht))
  intro T ht
  filter_upwards [frozen_bounds_ae hm hN loc X (flow T ht)] with t h
  intro a
  exact ⟨_,_,h a⟩

open CircleStrataPalette

/-- On the regular grid the strong-space geometry and the gradient exponent
can use exactly the 4N+1 sign strata, uniformly over every network width. -/
theorem live_circle_normalized (d : ℝ) (hd : 0<d) (y : Fin N → ℝ) (hN : 0<N) :
    ∃ C : ℝ, 0<C ∧ ∀ (m : ℕ), 0<m → ∀ z : ℝ → State m,
      (∀ T, 0≤T → IsFlow (grid N d) y (widthScale m) 1 T z) → BoundedPath z C := by
  classical
  let x := grid N d
  let B := liveMap N d
  obtain ⟨geo⟩ := fixed_geometry B (WithLp.toLp 2 y)
  let l := (2*mapCap B+‖(WithLp.toLp 2 y : Vec N)‖)^2
  refine ⟨pathConstant geo l,pathConstant_pos _ _,?_⟩
  intro m hm z flow
  let r := fun t => CircleFlowPath.residual x y (widthScale m) (z t)
  let loc := fun j => label hN (CircleStrataDynamics.hidden (z 0) j)
  have h0 : loss (r 0) ≤ l*radius m (z 0)^6 := by
    apply initial_loss_bound B loc _ _ _ hm hN
    apply Eq.trans _ (live_scaled_output hN hd _ (z 0))
    ext i
    simp [r,x,CircleFlowPath.residual]
  apply grouped_bounded_path geo hN l (sq_nonneg _) h0 (fun T ht => (flow T ht).ac)
    (fun T ht => loss_ac (flow T ht)) (fun T ht => loss_dissipation (by norm_num) (flow T ht))
  intro T ht
  filter_upwards [live_scaled_bounds_ae hm hN hd (flow T ht)] with t h
  intro a
  exact ⟨_,_,h a⟩

/-- All-seed conclusion in the original neural coordinates. The time integral
uses the Euclidean speed of (a,w/√τ), the loss's gradient metric. -/
structure PhysicalEndpoint (τ : ℝ) (z : ℝ → State m) (C : ℝ) : Prop where
  integrable : IntegrableOn (fun t => Real.sqrt (kinetic τ (curveVelocity z t))) (Ioi 0)
  length : (∫ t in Ioi 0, Real.sqrt (kinetic τ (curveVelocity z t))) ≤ C*radius m (z 0)^18
  parameters : ∃ e : State m, Tendsto z atTop (𝓝 e) ∧ ‖e‖ ≤ C*radius m (z 0)^18 ∧
    ∀ init : Option (State m),
      Tendsto (fun t => circleReadout (widthScale m) init (z t)) atTop
        (𝓝 (circleReadout (widthScale m) init e)) ∧
      |circleReadout (widthScale m) init e| ≤ C*radius m (z 0)^37

set_option maxHeartbeats 1200000 in
/-- Uniform polynomial control is preserved by undoing the hidden learning-rate
normalization and taking the actual angular integral defining the circle readout. -/
theorem restore_endpoint {τ C : ℝ} (hτ : 0<τ) (hC : 0<C) :
    ∃ K : ℝ, 0<K ∧ ∀ m : ℕ, 0<m → ∀ z : ℝ → State m,
      BoundedPath (fun t => normalize (Real.sqrt τ) (z t)) C → PhysicalEndpoint τ z K := by
  let d := Real.sqrt τ
  let W := 1+d⁻¹
  let A := C*W^18
  let E := (1+d)*(W+A)
  have hd : 0<d := Real.sqrt_pos.mpr hτ
  have hW : 1≤W := by dsimp [W]; linarith [inv_pos.mpr hd]
  have hWa : 0<W := by linarith
  have hA : 0<A := by dsimp [A]; positivity
  have hE : 0<E := by dsimp [E]; positivity
  let K := 1+A+E+2*E^2
  have hak : A≤K := by change _ ≤ 1+A+E+2*E^2; linarith only [hA,hE,sq_nonneg E]
  have hek : E≤K := by change _ ≤ 1+A+E+2*E^2; linarith only [hA,hE,sq_nonneg E]
  have hyk : 2*E^2≤K := by change 2*E^2≤1+A+E+2*E^2; linarith only [hA,hE]
  refine ⟨K,hA.trans_le hak,?_⟩
  intro m hm z h
  let w := fun t => normalize d (z t)
  let R := radius m (z 0)
  have hr : 1≤R := radius_one m _
  have hR : 0<R := by linarith
  have hn0 : ‖z 0‖ ≤ R := by dsimp [R,radius]; linarith [(show (0:ℝ) ≤ m by positivity)]
  have hmR : (m:ℝ) ≤ R := by dsimp [R,radius]; linarith [norm_nonneg (z 0)]
  have hR18 : R ≤ R^18 := by simpa using (pow_le_pow_right₀ hr (by decide : 1≤18))
  have hwR : radius m (w 0) ≤ W*R := by
    have hsz := norm_normalize_le hd (z 0)
    change 1+(m:ℝ)+‖normalize d (z 0)‖ ≤ W*(1+(m:ℝ)+‖z 0‖)
    change ‖normalize d (z 0)‖ ≤ W*‖z 0‖ at hsz
    nlinarith [mul_nonneg (sub_nonneg.mpr hW) (show 0 ≤ (m:ℝ) by positivity)]
  have hphys : (fun t => speed (curveVelocity w t)) = (fun t => Real.sqrt (kinetic τ (curveVelocity z t))) :=
    funext (physical_speed hτ z)
  have hlen : (∫ t in Ioi 0, speed (curveVelocity w t)) ≤ A*R^18 := calc
    _ ≤ C*radius m (w 0)^18 := h.length
    _ ≤ C*(W*R)^18 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (radius_one m _)) hwR 18) hC.le
    _ = _ := by rw [mul_pow, ←mul_assoc]
  refine ⟨hphys ▸ h.integrable,hphys ▸ hlen.trans (mul_le_mul_of_nonneg_right hak (by positivity)),?_⟩
  obtain ⟨e,he,hdisp⟩ := h.endpoint
  have hwe : ‖e‖ ≤ (W+A)*R^18 := by
    have hs := norm_normalize_le hd (z 0)
    have ha : ‖e-w 0‖ ≤ A*R^18 := hdisp.trans hlen
    have hb := norm_add_le (e-w 0) (w 0)
    rw [sub_add_cancel] at hb
    change ‖w 0‖ ≤ W*‖z 0‖ at hs
    have hc := mul_le_mul_of_nonneg_left (hn0.trans hR18) hWa.le
    linarith
  have hz : ‖restore d e‖ ≤ E*R^18 := calc
    _ ≤ (1+d)*‖e‖ := norm_restore_le hd e
    _ ≤ (1+d)*((W+A)*R^18) := mul_le_mul_of_nonneg_left hwe (by positivity)
    _ = E*R^18 := by dsimp [E]; ring
  have ht := restore_limit hd he
  refine ⟨restore d e,ht,hz.trans (mul_le_mul_of_nonneg_right hek (by positivity)),?_⟩
  intro init
  refine ⟨((circleReadout_continuous (widthScale m) init).tendsto _).comp ht,?_⟩
  calc
    _ ≤ 2 * |widthScale m| * m*‖restore d e‖^2 := circleReadout_bound _ _ _
    _ ≤ 2*1*R*(E*R^18)^2 := by gcongr; exact widthScale_le_one hm
    _ = (2*E^2)*R^37 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hyk (by positivity)

/-- All compatible live trajectories on the physical grid, at every hidden
learning rate τ>0. The same C works for all widths and initial states. -/
theorem live_physical_endpoint (y : Fin N → ℝ) (hN : 0<N) {τ : ℝ} (hτ : 0<τ) :
    ∃ C : ℝ, 0<C ∧ ∀ (m : ℕ), 0<m → ∀ z : ℝ → State m,
      (∀ T, 0≤T → IsFlow (circleInput N) y (widthScale m) τ T z) → PhysicalEndpoint τ z C := by
  obtain ⟨C,hC,est⟩ := live_circle_normalized (Real.sqrt τ) (Real.sqrt_pos.mpr hτ) y hN
  obtain ⟨K,hK,rest⟩ := restore_endpoint hτ hC
  refine ⟨K,hK,fun m hm z F => rest m hm z (est m hm _ ?_)⟩
  exact fun T ht => live_normalize hτ (F T ht)

/-- All physical trajectories of the model whose ReLU gates are frozen
globally at the initialization, including atypical initial states. -/
theorem frozen_physical_endpoint (y : Fin N → ℝ) (hN : 0<N) {τ : ℝ} (hτ : 0<τ) :
    ∃ C : ℝ, 0<C ∧ ∀ (m : ℕ), 0<m → ∀ z : ℝ → State m,
      (∀ T, 0≤T → IsFrozenFlow (physicalMask (N:=N) (z 0)) y (widthScale m) τ T z) →
        PhysicalEndpoint τ z C := by
  classical
  obtain ⟨C,hC,est⟩ := frozen_endpoint (frozenRows N (Real.sqrt τ)) y hN
  obtain ⟨K,hK,rest⟩ := restore_endpoint hτ hC
  refine ⟨K,hK,fun m hm z F => rest m hm z (est m hm
    (fun j => label hN (CircleStrataDynamics.hidden (z 0) j)) _ ?_)⟩
  exact fun T ht => frozen_grid_normalize hN hτ (F T ht)

/-- Formulation in terms of the ambient Clarke differential inclusion on the
actual live-network loss. Simultaneous zeros and arbitrary a.e. selections are allowed. -/
theorem live_clarke_endpoint (y : Fin N → ℝ) (hN : 0<N) {τ : ℝ} (hτ : 0<τ) :
    ∃ C : ℝ, 0<C ∧ ∀ (m : ℕ), 0<m → ∀ z : ℝ → State m,
      (∀ T, 0≤T → ∀ p, AbsolutelyContinuousOnInterval (fun t => z t p) 0 T) →
      (∀ᵐ t, 0≤t → curveVelocity z t ∈ CirclePathSelection.essentialGradientHull
        (CirclePathSelection.negativeLossGradient (circleInput N) y (widthScale m) τ) (z t)) →
      PhysicalEndpoint τ z C := by
  obtain ⟨C,hC,est⟩ := live_physical_endpoint y hN hτ
  refine ⟨C,hC,fun m hm z ac h => est m hm z (fun T ht => ?_)⟩
  apply flow_of_essential CirclePathSelection.circleInput_ne_zero (ac T ht)
  filter_upwards [h] with t hflow
  rw [uIcc_of_le ht]
  exact fun hm => hflow hm.1

/-- The same unconditional all-seed conclusion for the Clarke inclusion of
the globally frozen model, with the mask evaluated at the actual initial state. -/
theorem frozen_clarke_endpoint (y : Fin N → ℝ) (hN : 0<N) {τ : ℝ} (hτ : 0<τ) :
    ∃ C : ℝ, 0<C ∧ ∀ (m : ℕ), 0<m → ∀ z : ℝ → State m,
      (∀ T, 0≤T → ∀ p, AbsolutelyContinuousOnInterval (fun t => z t p) 0 T) →
      (∀ᵐ t, 0≤t → curveVelocity z t ∈ CirclePathSelection.essentialGradientHull
        (frozenGradient (physicalMask (N:=N) (z 0)) y (widthScale m) τ) (z t)) →
      PhysicalEndpoint τ z C := by
  obtain ⟨C,hC,est⟩ := frozen_physical_endpoint y hN hτ
  refine ⟨C,hC,fun m hm z ac h => est m hm z (fun T ht => ?_)⟩
  apply frozen_of_essential (ac T ht)
  filter_upwards [h] with t hflow
  rw [uIcc_of_le ht]
  exact fun hm => hflow hm.1

end CircleStrataEndpoint
