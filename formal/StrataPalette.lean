module
public import StrataDynamics
import all CircleFlowPath
import all CircleEscape
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! A gate palette for the regular circle grid. Angular coordinates are in
units of π/N, starting at the positive vertical ray. Each of the 2N rays
and each intervening open sector receives one index. The final index is the
origin, where every preactivation vanishes. -/
@[expose] public section
noncomputable section
namespace CircleStrataPalette
open CircleFlowPath CircleStrataDynamics Set MeasureTheory

abbrev Index (N : ℕ) := Option (Fin (2*N) × Bool)

theorem card_index (N : ℕ) : Fintype.card (Index N)=4*N+1 := by
  simp [Index]
  omega

def direction (N : ℕ) (u : ℝ) : Plane :=
  (Real.cos (Real.pi/2+Real.pi*u/N),Real.sin (Real.pi/2+Real.pi*u/N))

def representative (N : ℕ) : Index N → Plane
  | none => 0
  | some (k,b) => direction N ((k.val:ℝ) + if b then 1/2 else 0)

def code (N : ℕ) (p : Index N) := pattern (circleInput N) (representative N p)

theorem dot_direction {N : ℕ} (i : Fin N) (u : ℝ) :
    dot (circleInput N i) (direction N u) = -Real.sin (Real.pi*(u-2*i.val)/N) := by
  have h := Real.cos_sub (Real.pi/2+Real.pi*u/N) ((2*Real.pi/N)*i.val)
  rw [show Real.pi/2+Real.pi*u/N-2*Real.pi/N*i.val=Real.pi*(u-2*i.val)/N+Real.pi/2 by ring,
    Real.cos_add_pi_div_two] at h
  change Real.cos _ * Real.cos _ + Real.sin _ * Real.sin _ = _
  linarith only [h]

theorem zero_integer {N : ℕ} (hN : 0<N) (i : Fin N) {u : ℝ}
    (h : dot (circleInput N i) (direction N u)=0) : ∃ z:ℤ, u=(z:ℝ) := by
  rw [dot_direction,neg_eq_zero] at h
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp h
  refine ⟨2*(i.val:ℤ)+(N:ℤ)*j,?_⟩
  push_cast
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hh := (eq_div_iff hn).mp hj
  apply (mul_right_cancel₀ Real.pi_ne_zero)
  linarith only [hh]

theorem sector_code {N : ℕ} (hN : 0<N) (k : ℕ) {u v : ℝ}
    (hu : u∈Ioo (k:ℝ) (k+1)) (hv : v∈Ioo (k:ℝ) (k+1)) :
    pattern (circleInput N) (direction N u)=pattern (circleInput N) (direction N v) := by
  funext i
  let f := fun t => dot (circleInput N i) (direction N t)
  have nz (t : ℝ) (ht : t∈Ioo (k:ℝ) (k+1)) : f t≠0 := by
    intro eq
    obtain ⟨j,rfl⟩ := zero_integer hN i eq
    have h1 : (k:ℤ)<j := by exact_mod_cast ht.1
    have h2 : j<(k:ℤ)+1 := by exact_mod_cast ht.2
    omega
  have cf : Continuous f := by unfold f direction dot; fun_prop
  have same (a b : ℝ) (ha : a∈Ioo (k:ℝ) (k+1)) (hb : b∈Ioo (k:ℝ) (k+1))
      (pos : 0<f a) : 0<f b := by
    by_contra! bad
    obtain ⟨t,ht,eq⟩ := isPreconnected_Ioo.intermediate_value hb ha cf.continuousOn (show (0:ℝ)∈Icc (f b) (f a) from ⟨bad,pos.le⟩)
    exact nz t ht eq
  change (decide (0<f u),decide (f u=0))=(decide (0<f v),decide (f v=0))
  simp [show (0<f u ↔ 0<f v) from ⟨same u v hu hv,same v u hv hu⟩,nz u hu,nz v hv]

def scale (a : ℝ) (w : Plane) : Plane := (a*w.1,a*w.2)

theorem pattern_scale {N : ℕ} (x : Fin N → Plane) (w : Plane) {a : ℝ} (ha : 0<a) :
    pattern x (scale a w)=pattern x w := by
  funext i
  have e : dot (x i) (scale a w)=a*dot (x i) w := by unfold dot scale; ring
  simp [pattern,e,mul_pos_iff_of_pos_left ha,ha.ne']

theorem scaled_pattern {N : ℕ} (x : Fin N → Plane) (w : Plane) {a : ℝ} (ha : 0<a) :
    pattern (fun i => scale a (x i)) w=pattern x w := by
  funext i
  have e : dot (scale a (x i)) w=a*dot (x i) w := by unfold dot scale; ring
  simp [pattern,e,mul_pos_iff_of_pos_left ha,ha.ne']

private theorem polar {N : ℕ} (hN : 0<N) {w : Plane} (hw : w≠0) :
    ∃ a u : ℝ, 0<a ∧ 0≤u ∧ u<2*N ∧ w=scale a (direction N u) := by
  let Z : ℂ := ⟨w.1,w.2⟩
  have nz : Z≠0 := by
    intro h
    apply hw
    exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
  let s := Z.arg-Real.pi/2
  let d := if s<0 then s+2*Real.pi else s
  have ha := Complex.neg_pi_lt_arg Z
  have hb := Complex.arg_le_pi Z
  have hπ := Real.pi_pos
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hd : 0≤d ∧ d<2*Real.pi := by dsimp [d,s]; split <;> constructor <;> linarith
  refine ⟨‖Z‖,(N:ℝ)*d/Real.pi,norm_pos_iff.mpr nz,div_nonneg (mul_nonneg hn.le hd.1) hπ.le,?_,?_⟩
  · rw [div_lt_iff₀ hπ]
    nlinarith [mul_lt_mul_of_pos_left hd.2 hn]
  · have e : Real.pi*((N:ℝ)*d/Real.pi)/N=d := by field_simp
    unfold direction scale
    rw [e]
    have e1 : Real.cos (Real.pi/2+d)=Real.cos Z.arg ∧
        Real.sin (Real.pi/2+d)=Real.sin Z.arg := by
      dsimp only [d]
      split
      · rw [show Real.pi/2+(s+2*Real.pi)=Z.arg+2*Real.pi by dsimp [s]; ring]
        simp
      · rw [show Real.pi/2+s=Z.arg by dsimp [s]; ring]
        exact ⟨rfl,rfl⟩
    dsimp only
    rw [e1.1,e1.2,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]

/-- Every realized active-and-tied sign pattern belongs to this palette. -/
theorem covers {N : ℕ} (hN : 0<N) (w : Plane) :
    ∃ g:Index N, code N g=pattern (circleInput N) w := by
  by_cases hw : w=0
  · exact ⟨none,by subst w; rfl⟩
  obtain ⟨a,u,ha,hu,hu',rfl⟩ := polar hN hw
  rw [pattern_scale _ _ ha]
  let k := ⌊u⌋₊
  have h1 : (k:ℝ)≤u := Nat.floor_le hu
  have h2 : u<(k:ℝ)+1 := Nat.lt_floor_add_one u
  have hk : k<2*N := by exact_mod_cast h1.trans_lt hu'
  by_cases eq : u=(k:ℝ)
  · exact ⟨some (⟨k,hk⟩,false),by simp [code,representative,eq]⟩
  · refine ⟨some (⟨k,hk⟩,true),?_⟩
    change pattern _ (direction N ((k:ℝ)+1/2))=_
    exact sector_code hN k (by constructor <;> linarith) ⟨lt_of_le_of_ne h1 (Ne.symm eq),h2⟩

def label {N : ℕ} (hN : 0<N) (w : Plane) : Index N := (covers hN w).choose

@[simp] theorem label_code {N : ℕ} (hN : 0<N) (w : Plane) :
    code N (label hN w)=pattern (circleInput N) w := (covers hN w).choose_spec

def grid (N : ℕ) (d : ℝ) (i : Fin N) := scale d (circleInput N i)
def liveMap (N : ℕ) (d : ℝ) (g : Index N) := groupMap (grid N d) (code N g)
def frozenRows (N : ℕ) (d : ℝ) (g : Index N) := activeRows (grid N d) (code N g)

theorem live_scaled_output {m N : ℕ} (hN : 0<N) {d : ℝ} (hd : 0<d)
    (c : ℝ) (z : State m) :
    WithLp.toLp 2 (fun i => output c z (grid N d i)) =
      ∑ g, groupOutput (fiber (fun j => label hN (hidden z j)) g) c (liveMap N d g) z := by
  rw [show (∑ g, groupOutput (fiber (fun j => label hN (hidden z j)) g) c (liveMap N d g) z)=
    ∑ j,c • z (j,0) • liveMap N d (label hN (hidden z j)) (planeVec (hidden z j)) from
    sum_groupOutput _ _ _ _]
  have h := live_output_vec c (grid N d) z
  dsimp only at h
  rw [sum_groupOutput] at h
  have eq (w : Plane) : pattern (grid N d) w=pattern (circleInput N) w := scaled_pattern _ _ hd
  simpa only [liveMap,label_code,eq] using h

theorem live_scaled_bounds_ae {m N : ℕ} (hm : 0<m) (hN : 0<N) {d : ℝ} (hd : 0<d)
    {z : ℝ → State m} {y : Fin N → ℝ} {T : ℝ} (F : IsFlow (grid N d) y (widthScale m) 1 T z) :
    ∀ᵐ t, t∈uIcc 0 T →
    let r := WithLp.toLp 2 (residual (grid N d) y (widthScale m) (z t))
    let loc := fun j => label hN (hidden (z t) j)
    let B := liveMap N d
    let out := fun g => groupOutput (fiber loc g) (widthScale m) (B g) (z t)
    r+WithLp.toLp 2 y=∑ g,out g ∧
    CircleStrataProjection.GroupBounds B out (fun g => amplitude (fiber loc g) (z t))
      r ((N:ℝ)*Real.sqrt (m:ℝ)) (mapCap B*Real.sqrt (1+kinetic 1 (z 0))) N
      (speed (curveVelocity z t)) := by
  filter_upwards [live_atoms_ae F] with t ht
  intro h
  have e (w : Plane) : code N (label hN w)=pattern (grid N d) w :=
    (label_code hN w).trans (scaled_pattern (circleInput N) w hd).symm
  dsimp only
  constructor
  · rw [← live_scaled_output hN hd]
    ext i
    simp [CircleFlowPath.residual]
  · apply groupBounds hm hN
    · simpa only [liveMap,e] using ht h
    · exact live_balance (by norm_num) F t h

/-- Frozen training rows assigned by the strict initial positive mask; a
zero initial hidden vector gives the zero row at every training node. -/
theorem frozenRows_label {N : ℕ} (hN : 0<N) (d : ℝ) (w : Plane) (i : Fin N) :
    frozenRows N d (label hN w) i =
      if 0<dot (circleInput N i) w then grid N d i else 0 := by
  simp [frozenRows,label_code,activeRows,pattern]

/-- Physical/normalized coordinate map with d=√τ. -/
def factor {m : ℕ} (d : ℝ) (p : Coord m) := if p.2=0 then 1 else d
def normalize {m : ℕ} (d : ℝ) (z : State m) : State m := fun p => z p / factor d p
def restore {m : ℕ} (d : ℝ) (z : State m) : State m := fun p => z p * factor d p

theorem factor_pos {m : ℕ} {d : ℝ} (hd : 0<d) (p : Coord m) : 0<factor d p := by
  unfold factor; split <;> positivity

theorem restore_normalize {m : ℕ} {d : ℝ} (hd : 0<d) (z : State m) :
    restore d (normalize d z)=z := by funext p; exact div_mul_cancel₀ _ (factor_pos hd p).ne'

theorem pre_normalize {m : ℕ} {d : ℝ} (hd : 0<d) (z : State m) (x : Plane) (j : Fin m) :
    pre (normalize d z) j (scale d x)=pre z j x := by
  simp [pre,normalize,factor,scale]
  field_simp

theorem residual_normalize {m N : ℕ} {d : ℝ} (hd : 0<d) (z : State m) (x : Fin N → Plane)
    (y : Fin N → ℝ) (c : ℝ) :
    residual (fun i => scale d (x i)) y c (normalize d z)=residual x y c z := by
  funext i
  simp [CircleFlowPath.residual,output,pre_normalize hd,normalize,factor]

theorem bilResidual_normalize {m N : ℕ} {d : ℝ} (hd : 0<d) (z : State m) (X : Fin m → Fin N → Plane)
    (y : Fin N → ℝ) (c : ℝ) :
    bilResidual c (fun j i => scale d (X j i)) y (normalize d z)=bilResidual c X y z := by
  funext i
  simp [bilResidual,bilOutput,dot_hidden,pre_normalize hd,normalize,factor]

private theorem velocity_normalize {m N : ℕ} {d τ : ℝ} (hd : 0<d) (sq : d^2=τ)
    (J : Fin N → State m) (r : Fin N → ℝ) :
    velocity 1 (fun i p => J i p*factor d p) r=normalize d (velocity τ J r) := by
  funext p
  have e : factor d p ^ 2 = rate τ p := by unfold factor rate; split <;> simp_all
  have np := (factor_pos hd p).ne'
  dsimp only [velocity,gradient,normalize]
  simp only [rate,ite_self,neg_one_mul]
  simp_rw [← mul_assoc,← Finset.sum_mul]
  rw [← show rate τ p=ite (p.2=0) 1 τ from rfl,← e]
  field_simp

private theorem live_row_scale {m : ℕ} {d : ℝ} (hd : 0<d) (z : State m) (x : Plane)
    (c : ℝ) (g : Fin m → ℝ) (p : Coord m) :
    row c (normalize d z) (scale d x) g p=row c z x g p*factor d p := by
  rcases p with ⟨j,k⟩
  fin_cases k
  · simp [row,pre_normalize hd,factor]
  all_goals simp [row,normalize,factor,scale]; ring

private theorem frozen_row_scale {m : ℕ} {d : ℝ} (hd : 0<d) (z : State m) (X : Fin m → Plane)
    (c : ℝ) (p : Coord m) :
    bilRow c (fun j => scale d (X j)) (normalize d z) p=bilRow c X z p*factor d p := by
  rcases p with ⟨j,k⟩
  fin_cases k
  · simp [bilRow,dot_hidden,pre_normalize hd,factor]
  all_goals simp [bilRow,normalize,factor,scale]; ring

theorem live_normalize {m N : ℕ} {x : Fin N → Plane} {y : Fin N → ℝ} {τ c T : ℝ} {z : ℝ → State m}
    (hτ : 0<τ) (F : IsFlow x y c τ T z) :
    IsFlow (fun i => scale (Real.sqrt τ) (x i)) y c 1 T (fun t => normalize (Real.sqrt τ) (z t)) := by
  let d := Real.sqrt τ
  have hd : 0<d := Real.sqrt_pos.mpr hτ
  refine ⟨fun p => ?_,?_⟩
  · simpa only [normalize,div_eq_inv_mul] using (F.ac p).const_mul (factor d p)⁻¹
  · filter_upwards [F.compatible] with t ht
    intro hm
    obtain ⟨g,hg,hD⟩ := ht hm
    refine ⟨g,fun i j => by rw [pre_normalize (Real.sqrt_pos.mpr hτ)]; exact hg i j,fun p => ?_⟩
    change HasDerivAt _ (velocity 1 (fun i => row c (normalize d (z t)) (scale d (x i)) (g i))
      (residual (fun i => scale d (x i)) y c (normalize d (z t))) p) t
    rw [residual_normalize hd]
    simp_rw [funext (live_row_scale hd _ _ _ _)]
    rw [velocity_normalize hd (Real.sq_sqrt hτ.le)]
    exact (hD p).div_const _

theorem frozen_normalize {m N : ℕ} {X : Fin m → Fin N → Plane} {y : Fin N → ℝ}
    {τ c T : ℝ} {z : ℝ → State m} (hτ : 0<τ) (F : IsFrozenFlow X y c τ T z) :
    IsFrozenFlow (fun j i => scale (Real.sqrt τ) (X j i)) y c 1 T
      (fun t => normalize (Real.sqrt τ) (z t)) := by
  let d := Real.sqrt τ
  have hd : 0<d := Real.sqrt_pos.mpr hτ
  refine ⟨fun p => ?_,?_⟩
  · simpa only [normalize,div_eq_inv_mul] using (F.ac p).const_mul (factor d p)⁻¹
  · filter_upwards [F.ode] with t ht
    intro hm p
    change HasDerivAt _ (velocity 1 (fun i => bilRow c (fun j => scale d (X j i)) (normalize d (z t)))
      (bilResidual c (fun j i => scale d (X j i)) y (normalize d (z t))) p) t
    rw [bilResidual_normalize hd]
    simp_rw [funext (frozen_row_scale hd _ _ _)]
    rw [velocity_normalize hd (Real.sq_sqrt hτ.le)]
    exact (ht hm p).div_const _

theorem curveVelocity_normalize {m : ℕ} (d : ℝ) (z : ℝ → State m) (t : ℝ) :
    curveVelocity (fun s => normalize d (z s)) t=normalize d (curveVelocity z t) := by
  funext p
  exact deriv_div_const _

theorem kinetic_normalize {m : ℕ} {τ : ℝ} (hτ : 0<τ) (v : State m) :
    kinetic 1 (normalize (Real.sqrt τ) v)=kinetic τ v := by
  unfold kinetic
  apply Finset.sum_congr rfl
  intro p _
  unfold normalize rate factor
  split <;> simp [div_pow,Real.sq_sqrt hτ.le]

theorem physical_speed {m : ℕ} {τ : ℝ} (hτ : 0<τ) (z : ℝ → State m) (t : ℝ) :
    speed (curveVelocity (fun s => normalize (Real.sqrt τ) (z s)) t)=
      Real.sqrt (kinetic τ (curveVelocity z t)) := by
  rw [curveVelocity_normalize,speed,kinetic_normalize hτ]

theorem norm_normalize_le {m : ℕ} {d : ℝ} (hd : 0<d) (z : State m) :
    ‖normalize d z‖≤(1+d⁻¹)*‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro p
  have h : |z p|≤‖z‖ := norm_le_pi_norm z p
  change |z p / factor d p| ≤ _
  rw [abs_div,abs_of_pos (factor_pos hd p)]
  unfold factor
  split
  · simp only [div_one]; nlinarith [mul_nonneg (inv_nonneg.mpr hd.le) (norm_nonneg z)]
  · rw [div_eq_inv_mul]
    calc _ ≤ d⁻¹*‖z‖ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)
         _ ≤ _ := by nlinarith [norm_nonneg z]

theorem norm_restore_le {m : ℕ} {d : ℝ} (hd : 0<d) (z : State m) :
    ‖restore d z‖≤(1+d)*‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro p
  have hp : factor d p≤1+d := by unfold factor; split <;> linarith
  change |z p * factor d p| ≤ _
  rw [abs_mul,abs_of_pos (factor_pos hd p),mul_comm]
  exact mul_le_mul hp (norm_le_pi_norm z p) (abs_nonneg _) (by positivity)

open Filter
open scoped Topology
theorem restore_limit {m : ℕ} {d : ℝ} (hd : 0<d) {z : ℝ → State m} {e : State m}
    (h : Tendsto (fun t => normalize d (z t)) atTop (𝓝 e)) :
    Tendsto z atTop (𝓝 (restore d e)) := by
  have hc : Continuous (restore (m:=m) d) := by unfold restore; fun_prop
  simpa only [Function.comp_def,restore_normalize hd] using hc.continuousAt.tendsto.comp h

/-- Physical query on the full input circle. With an initial state, every
off-grid gate is frozen at that initial projection; without one it is live. -/
def circlePoint (θ : ℝ) : Plane := (Real.cos θ,Real.sin θ)
def queryFeature {m : ℕ} (init : Option (State m)) (z : State m) (j : Fin m) (θ : ℝ) :=
  match init with
  | none => max (pre z j (circlePoint θ)) 0
  | some z₀ => if 0<pre z₀ j (circlePoint θ) then pre z j (circlePoint θ) else 0

def query {m : ℕ} (c : ℝ) (init : Option (State m)) (z : State m) (θ : ℝ) :=
  c*∑ j,z (j,0)*queryFeature init z j θ

def circleReadout {m : ℕ} (c : ℝ) (init : Option (State m)) (z : State m) :=
  (1/(2*Real.pi))*∫ θ in Icc 0 (2*Real.pi), query c init z θ

theorem query_bound {m : ℕ} (c : ℝ) (init : Option (State m)) (z : State m) (θ : ℝ) :
    |query c init z θ|≤2*|c| *(m:ℝ)*‖z‖^2 := by
  have pr (j : Fin m) : |pre z j (circlePoint θ)|≤2*‖z‖ := by
    unfold pre circlePoint
    dsimp
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hv (k : Fin 3) : |z (j,k)|≤‖z‖ := norm_le_pi_norm z _
    linarith [mul_le_mul (abs_le.mpr ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩) (hv 1)
      (abs_nonneg _) zero_le_one,mul_le_mul (abs_le.mpr ⟨Real.neg_one_le_sin θ,Real.sin_le_one θ⟩) (hv 2)
      (abs_nonneg _) zero_le_one]
  have feat (j : Fin m) : |queryFeature init z j θ|≤2*‖z‖ := by
    cases init with
    | none => exact (by rw [queryFeature,abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _) : _≤|pre z j (circlePoint θ)|).trans (pr j)
    | some z₀ => dsimp [queryFeature]; split <;> simp_all
  rw [query,abs_mul]
  have su := Finset.abs_sum_le_sum_abs (fun j : Fin m => z (j,0)*queryFeature init z j θ) Finset.univ
  calc _ ≤ |c| *∑ j,|z (j,0)*queryFeature init z j θ| := mul_le_mul_of_nonneg_left su (abs_nonneg _)
       _ ≤ |c| *∑ _ : Fin m,‖z‖*(2*‖z‖) := by
          gcongr with j
          rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm z _) (feat j) (abs_nonneg _) (norm_nonneg _)
       _ = _ := by simp; ring

theorem circleReadout_bound {m : ℕ} (c : ℝ) (init : Option (State m)) (z : State m) :
    |circleReadout c init z|≤2*|c| *(m:ℝ)*‖z‖^2 := by
  let μ := volume.restrict (Icc 0 (2*Real.pi))
  have sz : μ.real univ = 2*Real.pi := by simp [μ,Measure.real,Real.volume_Icc,Real.pi_pos.le]
  have hb := norm_integral_le_of_norm_le_const (f:=query c init z) (μ:=μ) (ae_of_all _ (query_bound c init z))
  change |(1/(2*Real.pi)) * (∫ θ,query c init z θ ∂μ)|≤_
  rw [abs_mul,abs_of_pos (by positivity : 0<1/(2*Real.pi)),one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  simpa only [Real.norm_eq_abs,sz] using hb

theorem circleReadout_continuous {m : ℕ} (c : ℝ) (init : Option (State m)) :
    Continuous (circleReadout c init) := by
  let μ := volume.restrict (Icc 0 (2*Real.pi))
  have mq (z : State m) : Measurable (query c init z) := by
    unfold query
    apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro j _
    apply Measurable.const_mul
    cases init with
    | none => unfold queryFeature circlePoint pre; fun_prop
    | some z₀ =>
      apply Measurable.ite
      · apply measurableSet_lt measurable_const
        unfold pre circlePoint; fun_prop
      · unfold pre circlePoint; fun_prop
      · exact measurable_const
  have cq (θ : ℝ) : Continuous (fun z => query c init z θ) := by
    unfold query
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul (continuous_apply _)
    cases init with
    | none => unfold queryFeature pre; fun_prop
    | some z₀ => simp only [queryFeature]; split <;> (try unfold pre) <;> fun_prop
  apply continuous_iff_continuousAt.mpr
  intro z
  apply ContinuousAt.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (fun _ => 2*|c| *(m:ℝ)*(‖z‖+1)^2)
  · exact Eventually.of_forall fun v => (mq v).aestronglyMeasurable
  · have ev : ∀ᶠ v in 𝓝 z, ‖v‖ < ‖z‖+1 := continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith)
    filter_upwards [ev] with v hv
    exact ae_of_all _ fun θ => (query_bound c init v θ).trans (by gcongr)
  · exact integrable_const _
  · exact ae_of_all _ fun θ => (cq θ).continuousAt

/-- The two readout conventions as ordinary normalized interval integrals. -/
theorem circleReadout_frozen_interval {m : ℕ} (z₀ z : State m) :
    circleReadout (widthScale m) (some z₀) z =
      (∫ θ in 0..2*Real.pi,(∑ j,z (j,0)*(if 0<pre z₀ j (Real.cos θ, Real.sin θ)
        then pre z j (Real.cos θ,Real.sin θ) else 0))/Real.sqrt (m:ℝ))/(2*Real.pi) := by
  rw [circleReadout,intervalIntegral.integral_of_le (by positivity),integral_Icc_eq_integral_Ioc]
  simp only [query,queryFeature,circlePoint,widthScale,div_eq_inv_mul,mul_one]
  congr 1

theorem circleReadout_live_interval {m : ℕ} (z : State m) :
    circleReadout (widthScale m) none z =
      (∫ θ in 0..2*Real.pi,(∑ j,z (j,0)*max (pre z j (Real.cos θ,Real.sin θ)) 0)/
        Real.sqrt (m:ℝ))/(2*Real.pi) := by
  rw [circleReadout,intervalIntegral.integral_of_le (by positivity),integral_Icc_eq_integral_Ioc]
  simp only [query,queryFeature,circlePoint,widthScale,div_eq_inv_mul,mul_one]

/-- Count distinct realized patterns as opposed to counting all formal bitstrings. -/
theorem card_realized {N : ℕ} (hN : 0<N) :
    (Set.range (pattern (circleInput N))).ncard ≤ 4*N+1 := by
  have sub : Set.range (pattern (circleInput N)) ⊆ (code N) '' univ := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨g,e⟩ := covers hN w
    exact ⟨g,mem_univ _,e⟩
  apply (Set.ncard_le_ncard sub).trans
  simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,card_index] using
    (Set.ncard_image_le (f:=code N) (s:=univ))

/-- The physical frozen model uses the initial hemisphere, including at
off-grid query points. The scaled training rows are literally the palette rows. -/
def physicalMask {N m : ℕ} (z₀ : State m) (j : Fin m) (i : Fin N) : Plane :=
  if 0<pre z₀ j (circleInput N i) then circleInput N i else 0

theorem frozen_grid_normalize {m N : ℕ} (hN : 0<N) {y : Fin N → ℝ}
    {τ c T : ℝ} {z : ℝ → State m} (hτ : 0<τ)
    (F : IsFrozenFlow (physicalMask (N:=N) (z 0)) y c τ T z) :
    IsFrozenFlow (fun j => frozenRows N (Real.sqrt τ) (label hN (hidden (z 0) j)))
      y c 1 T (fun t => normalize (Real.sqrt τ) (z t)) := by
  convert frozen_normalize hτ F using 1
  funext j i
  rw [frozenRows_label]
  simp only [physicalMask,dot_hidden]
  split
  · rfl
  · ext <;> simp [scale]

end CircleStrataPalette
