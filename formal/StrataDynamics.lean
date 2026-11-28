module
public import CirclePathSelection
public import StrataProjection
import all CirclePathSelection
import all CircleFlowPath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Instantaneous stratum dynamics and balance for finite circle networks.
The hidden coordinates are Cartesian. Taking the layer rate equal to one
and multiplying the training rows by √τ gives the normalized coordinates
of the endpoint proof. The finite output maps below apply to every realized
gate pattern and arbitrary finite dimensions. -/
@[expose] public section
noncomputable section
open CircleFlowPath MeasureTheory Set
namespace CircleStrataDynamics

abbrev Plane := ℝ × ℝ
def dot (w e : Plane) := w.1*e.1+w.2*e.2
def hidden {m : ℕ} (z : State m) (j : Fin m) : Plane := (z (j,1),z (j,2))
abbrev Pattern (N : ℕ) := Fin N → Bool × Bool

/-- Record the active half-planes and all zero constraints independently. -/
def pattern {N : ℕ} (x : Fin N → Plane) (w : Plane) : Pattern N :=
  fun i => (decide (0<dot (x i) w), decide (dot (x i) w=0))

def tangent {N : ℕ} (x : Fin N → Plane) (g : Pattern N) (e : Plane) :=
  ∀ i, (g i).2=true → dot (x i) e=0

def activeRows {N : ℕ} (x : Fin N → Plane) (g : Pattern N) (i : Fin N) : Plane :=
  if (g i).1 then x i else 0

def force {N : ℕ} (X : Fin N → Plane) (r : Fin N → ℝ) (e : Plane) :=
  (1/(N:ℝ))*∑ i,r i*dot (X i) e

def bilOutput {m N : ℕ} (c : ℝ) (X : Fin m → Fin N → Plane) (z : State m) (i : Fin N) :=
  c*∑ j,z (j,0)*dot (X j i) (hidden z j)

def bilResidual {m N : ℕ} (c : ℝ) (X : Fin m → Fin N → Plane) (y : Fin N → ℝ)
    (z : State m) (i : Fin N) := bilOutput c X z i-y i

@[simp] theorem zero_dot (e : Plane) : dot 0 e = 0 := by simp [dot]

theorem dot_hidden {m : ℕ} (x : Plane) (z : State m) (j : Fin m) :
    dot x (hidden z j) = pre z j x := by rw [dot,hidden,pre]

/-- A finite pattern really represents the neural output at the specified
state, including neurons on grid hyperplanes or at the origin. -/
theorem live_output {m N : ℕ} (x : Fin N → Plane) (z : State m) (c : ℝ) (i : Fin N) :
    output c z (x i) = bilOutput c (fun j => activeRows x (pattern x (hidden z j))) z i := by
  unfold output bilOutput
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change _*max (dot (x i) (hidden z j)) 0 = _
  by_cases h : 0<dot (x i) (hidden z j)
  · simp [activeRows,pattern,h,max_eq_left h.le]
  · simp [activeRows,pattern,h,max_eq_right (le_of_not_gt h)]

theorem self_tangent {N : ℕ} (x : Fin N → Plane) (w : Plane) :
    tangent x (pattern x w) w := by
  intro i hi
  simpa [pattern] using hi

/-- Changing a tied gate never changes its contraction against a tangent
vector. This scalar identity also includes tangent frames of dimension 0. -/
theorem admissible_tangent {N : ℕ} (x : Fin N → Plane) (w e : Plane) (g : Fin N → ℝ)
    (hg : ∀ i, Admissible (dot (x i) w) (g i)) (he : tangent x (pattern x w) e) (i : Fin N) :
    g i*dot (x i) e = dot (activeRows x (pattern x w) i) e := by
  rcases lt_trichotomy (dot (x i) w) 0 with h|h|h
  · simp [activeRows,pattern,not_lt.mpr h.le,(hg i).2.2.2 h]
  · have hz := he i (by simp [pattern,h])
    simp [activeRows,pattern,h,hz]
  · simp [activeRows,pattern,h,(hg i).2.2.1 h]

private theorem zero_derivative {f : ℝ → ℝ} {s d : ℝ} (h : f s=0)
    (hd : HasDerivAt f d s) (hk : DifferentiableAt ℝ (fun v => max (f v) 0) s) : d=0 := by
  have ha : Admissible (f s) 0 := by simp [Admissible,h]
  have hb : Admissible (f s) 1 := by simp [Admissible,h]
  simpa using ((relu_derivative hd hk hb).unique (relu_derivative hd hk ha))

theorem ae_velocity_tangent {m N : ℕ} {z : ℝ → State m} {T : ℝ} (x : Fin N → Plane)
    (ac : ∀ p, AbsolutelyContinuousOnInterval (fun t => z t p) 0 T) :
    ∀ᵐ t, t∈uIcc 0 T → ∀ j, tangent x (pattern x (hidden (z t) j)) (hidden (curveVelocity z t) j) := by
  have hd : ∀ᵐ t, ∀ p, t∈uIcc 0 T → DifferentiableAt ℝ (fun s => z s p) t :=
    ae_all_iff.mpr fun p => (ac p).ae_differentiableAt
  have hk : ∀ᵐ t, ∀ i j, t∈uIcc 0 T → DifferentiableAt ℝ (fun s => max (pre (z s) j (x i)) 0) t :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (acfeature ac j (x i)).ae_differentiableAt
  filter_upwards [hd,hk] with t h k
  intro ht j i hi
  have hp : HasDerivAt (fun s => pre (z s) j (x i)) (pre (curveVelocity z t) j (x i)) t :=
    ((h (j,1) ht).hasDerivAt.const_mul (x i).1).add ((h (j,2) ht).hasDerivAt.const_mul (x i).2)
  rw [dot_hidden]
  apply zero_derivative _ hp (k i j ht)
  simpa [pattern,dot_hidden] using hi

private theorem velocity_hidden {m N : ℕ} (τ c : ℝ) (x : Fin N → Plane) (z : State m)
    (g : Fin N → Fin m → ℝ) (r : Fin N → ℝ) (j : Fin m) (e : Plane) :
    dot (hidden (velocity τ (fun i => row c z (x i) (g i)) r) j) e =
      -τ*c*z (j,0)*((1/(N:ℝ))*∑ i, r i*(g i j*dot (x i) e)) := by
  dsimp [dot,hidden,velocity,gradient,row,rate]
  ring_nf
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [show ∀ (a b : ℝ), -a-b = -(a+b) by intros;ring, neg_inj,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem velocity_readout {m N : ℕ} (τ c : ℝ) (x : Fin N → Plane) (z : State m)
    (g : Fin N → Fin m → ℝ) (r : Fin N → ℝ) (j : Fin m) :
    velocity τ (fun i => row c z (x i) (g i)) r (j,0) =
    -c*((1/(N:ℝ))*∑ i,r i*max (pre z j (x i)) 0) := by
  dsimp [velocity,gradient,row,rate]
  ring_nf
  simp only [Finset.mul_sum,neg_inj]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Instantaneous derivatives in every tangent direction at the actual
varying stratum. The force only uses its finite active mask. -/
theorem live_grouped_ae {m N : ℕ} {z : ℝ → State m} {x : Fin N → Plane} {y : Fin N → ℝ}
    {c τ T : ℝ} (F : IsFlow x y c τ T z) :
    ∀ᵐ t, t∈uIcc 0 T → ∀ j, let w := hidden (z t) j
      let G := pattern x w
      let H := force (activeRows x G) (residual x y c (z t))
      tangent x G (hidden (curveVelocity z t) j) ∧
      curveVelocity z t (j,0) = -c*H w ∧
      ∀ e, tangent x G e → dot (hidden (curveVelocity z t) j) e = -τ*c*z t (j,0)*H e := by
  filter_upwards [ae_velocity_tangent x F.ac,F.compatible] with t htan hf
  intro ht j
  obtain ⟨g,hg,hv⟩ := hf ht
  have vel : curveVelocity z t = _ := funext fun p => (hv p).deriv
  refine ⟨htan ht j,?_,?_⟩
  · rw [vel,velocity_readout]
    unfold force
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [←gate_times_input (hg i j)]
    exact congrArg (fun s => residual x y c (z t) i*s)
      (admissible_tangent x (hidden (z t) j) (hidden (z t) j) (fun i => g i j) (fun i => hg i j) (self_tangent x _) i)
  · intro e he
    rw [vel,velocity_hidden]
    unfold force
    simp only [admissible_tangent x (hidden (z t) j) e (fun i => g i j) (fun i => hg i j) he]


/-- The input direction must be nonzero for the predecessor's chamber
identity. Every node on the circle has this property. The essential
gradient hull allows every measurable Clarke choice, even when several
constraints are simultaneously active. -/
theorem flow_of_essential {m N : ℕ} {z : ℝ → State m} {x : Fin N → Plane} {y : Fin N → ℝ}
    {c τ T : ℝ} (hx : ∀ i,x i≠0)
    (ac : ∀ p, AbsolutelyContinuousOnInterval (fun t => z t p) 0 T)
    (h : ∀ᵐ t, t∈uIcc 0 T → curveVelocity z t ∈
      CirclePathSelection.essentialGradientHull (CirclePathSelection.negativeLossGradient x y c τ) (z t)) :
    IsFlow x y c τ T z := by
  apply isFlow_of_incident ac
  filter_upwards [h] with t ht
  intro hm
  apply CirclePathSelection.chamberField_subset_incident
  rw [CirclePathSelection.chamberField_eq_essentialGradientHull x hx]
  exact ht hm

/-- Jacobian of a finite bilinear neural output. Each neuron's row may come
from its own frozen mask, or from a fixed tangent-coordinate chart. -/
def bilRow {m : ℕ} (c : ℝ) (X : Fin m → Plane) (z : State m) : State m := fun p =>
  c * ![dot (X p.1) (hidden z p.1),z (p.1,0)*(X p.1).1,z (p.1,0)*(X p.1).2] p.2

theorem bilRow_apply {m : ℕ} (c : ℝ) (X : Fin m → Plane) (z v : State m) :
    pair (bilRow c X z) v = c*∑ j, (v (j,0)*dot (X j) (hidden z j) + z (j,0)*dot (X j) (hidden v j)) := by
  rw [pair,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Fin.sum_univ_three,bilRow,dot,hidden]
  ring

theorem bilOutput_deriv {m N : ℕ} {z : ℝ → State m} {v : State m} {t : ℝ}
    (c : ℝ) (X : Fin m → Fin N → Plane) (i : Fin N)
    (h : ∀ p, HasDerivAt (fun s => z s p) (v p) t) :
    HasDerivAt (fun t => bilOutput c X (z t) i) (pair (bilRow c (fun j => X j i) (z t)) v) t := by
  rw [bilRow_apply]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  have hp : HasDerivAt (fun s => dot (X j i) (hidden (z s) j)) (dot (X j i) (hidden v j)) t :=
    ((h (j,1)).const_mul (X j i).1).add ((h (j,2)).const_mul (X j i).2)
  exact (h (j,0)).mul hp

/-- The physical ODE on a globally fixed gate mask, for example
X j i = indicator(w₀j · x_i > 0) x_i, in actual parameter coordinates. -/
structure IsFrozenFlow {m N : ℕ} (X : Fin m → Fin N → Plane) (y : Fin N → ℝ) (c τ T : ℝ)
    (z : ℝ → State m) : Prop where
  ac : ∀ p, AbsolutelyContinuousOnInterval (fun t => z t p) 0 T
  ode : ∀ᵐ t, t∈uIcc 0 T → ∀ p, HasDerivAt (fun s => z s p)
    (velocity τ (fun i => bilRow c (fun j => X j i) (z t)) (bilResidual c X y (z t)) p) t

/-- Exact adjoint contractions of the smooth, fixed-mask network. -/
theorem frozen_field {m N : ℕ} (τ c : ℝ) (X : Fin m → Fin N → Plane) (z : State m)
    (r : Fin N → ℝ) (j : Fin m) :
    let v := velocity τ (fun i => bilRow c (fun k => X k i) z) r
    v (j,0) = -c*force (X j) r (hidden z j) ∧
    ∀ e, dot (hidden v j) e = -τ*c*z (j,0)*force (X j) r e := by
  constructor
  · dsimp [velocity,gradient,bilRow,rate,force]
    ring_nf
    simp only [Finset.mul_sum,neg_inj]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro e
    dsimp [dot,hidden,velocity,gradient,bilRow,rate,force]
    ring_nf
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [show ∀ (a b : ℝ), -a-b = -(a+b) by intros;ring,neg_inj,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem frozen_grouped_ae {m N : ℕ} {z : ℝ → State m} {X : Fin m → Fin N → Plane}
    {y : Fin N → ℝ} {c τ T : ℝ} (F : IsFrozenFlow X y c τ T z) :
    ∀ᵐ t, t∈uIcc 0 T → ∀ j,
      let H := force (X j) (bilResidual c X y (z t))
      curveVelocity z t (j,0) = -c*H (hidden (z t) j) ∧
      ∀ e, dot (hidden (curveVelocity z t) j) e = -τ*c*z t (j,0)*H e := by
  filter_upwards [F.ode] with t ht
  intro hm j
  have vel : curveVelocity z t = _ := funext fun p => (ht hm p).deriv
  rw [vel]
  apply frozen_field

theorem frozen_dissipation {m N : ℕ} {z : ℝ → State m} {X : Fin m → Fin N → Plane}
    {y : Fin N → ℝ} {c τ T : ℝ} (hτ : 0<τ) (F : IsFrozenFlow X y c τ T z) :
    ∀ᵐ t, t∈uIcc 0 T → HasDerivAt (fun s => loss (bilResidual c X y (z s)))
      (-kinetic τ (curveVelocity z t)) t := by
  filter_upwards [F.ode] with t ht
  intro hm
  let J := fun i => bilRow c (fun j => X j i) (z t)
  let r := bilResidual c X y (z t)
  have vel : curveVelocity z t = velocity τ J r := funext fun p => (ht hm p).deriv
  have h (i : Fin N) : HasDerivAt (fun s => bilResidual c X y (z s) i) (pair (J i) (velocity τ J r)) t :=
    (bilOutput_deriv c X i (ht hm)).sub_const _
  have chain := (HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => (h i).pow 2).const_mul (1/(2*(N:ℝ)))
  convert chain using 1
  · rfl
  rw [vel,←weighted_descent τ hτ,adjoint]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [r]
  ring

/-- A per-neuron conservation law. The physical hidden coordinates are
weighted by the reciprocal of the hidden layer learning rate. -/
def balance {m : ℕ} (τ : ℝ) (z : State m) (j : Fin m) := z (j,0)^2-dot (hidden z j) (hidden z j)/τ

private theorem balance_from_work {m : ℕ} {z : ℝ → State m} {T τ : ℝ} (hτ : 0<τ)
    (ac : ∀ p, AbsolutelyContinuousOnInterval (fun t => z t p) 0 T)
    (aew : ∀ᵐ t, t∈uIcc 0 T → ∀ j, dot (hidden (curveVelocity z t) j) (hidden (z t) j) =
      τ*z t (j,0)*curveVelocity z t (j,0)) :
    ∀ t∈uIcc 0 T, ∀ j,balance τ (z t) j=balance τ (z 0) j := by
  intro u hu j
  have A : AbsolutelyContinuousOnInterval (fun t => balance τ (z t) j) 0 T := by
    simp only [balance,dot,hidden,pow_two,div_eq_inv_mul]
    exact ((ac (j,0)).fun_mul (ac (j,0))).fun_sub
      ((((ac (j,1)).fun_mul (ac (j,1))).fun_add ((ac (j,2)).fun_mul (ac (j,2)))).const_mul _)
  have hd : ∀ᵐ t, ∀ p, t∈uIcc 0 T → DifferentiableAt ℝ (fun s => z s p) t :=
    ae_all_iff.mpr fun p => (ac p).ae_differentiableAt
  have hz : ∀ᵐ t, t∈uIcc 0 T → HasDerivAt (fun s => balance τ (z s) j) 0 t := by
    filter_upwards [hd,aew] with t ht hw
    intro hm
    have D (p) : HasDerivAt (fun s => z s p) (curveVelocity z t p) t := (ht p hm).hasDerivAt
    have dm := ((D (j,0)).pow 2).sub ((((D (j,1)).mul (D (j,1))).add
      ((D (j,2)).mul (D (j,2)))).div_const τ)
    apply dm.congr_deriv
    have h := hw hm j
    dsimp [dot,hidden] at h
    field_simp
    norm_num
    nlinarith
  obtain ⟨C,hC⟩ := A.const_of_ae_hasDerivAt_zero hz
  exact (hC u hu).trans (hC 0 left_mem_uIcc).symm

theorem live_balance {m N : ℕ} {z : ℝ → State m} {x : Fin N → Plane} {y : Fin N → ℝ}
    {c τ T : ℝ} (hτ : 0<τ) (F : IsFlow x y c τ T z) :
    ∀ t∈uIcc 0 T, ∀ j,balance τ (z t) j=balance τ (z 0) j := by
  apply balance_from_work hτ F.ac
  filter_upwards [live_grouped_ae F] with t ht
  intro hm j
  obtain ⟨_,ha,he⟩ := ht hm j
  rw [he _ (self_tangent x _),ha]
  ring

theorem frozen_balance {m N : ℕ} {z : ℝ → State m} {X : Fin m → Fin N → Plane}
    {y : Fin N → ℝ} {c τ T : ℝ} (hτ : 0<τ) (F : IsFrozenFlow X y c τ T z) :
    ∀ t∈uIcc 0 T, ∀ j,balance τ (z t) j=balance τ (z 0) j := by
  apply balance_from_work hτ F.ac
  filter_upwards [frozen_grouped_ae F] with t ht
  intro hm j
  obtain ⟨ha,he⟩ := ht hm j
  rw [he,ha]
  ring


open scoped InnerProductSpace
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
def planeVec (e : Plane) : Vec 2 := WithLp.toLp 2 ![e.1,e.2]
def coords (e : Vec 2) : Plane := (e 0,e 1)

@[simp] theorem coords_planeVec (e : Plane) : coords (planeVec e)=e := by simp [coords,planeVec]
@[simp] theorem planeVec_coords (e : Vec 2) : planeVec (coords e)=e := by
  ext k
  fin_cases k <;> simp [coords,planeVec]

theorem inner_coords (v w : Vec 2) : ⟪v,w⟫_ℝ=dot (coords v) (coords w) := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,coords,dot]
  ring

def tangentSpace {N : ℕ} (x : Fin N → Plane) (g : Pattern N) : Submodule ℝ (Vec 2) where
  carrier := {u | tangent x g (coords u)}
  zero_mem' := by intro i _; simp [coords,dot]
  add_mem' := by
    intro a b ha hb i hi
    have q := ha i hi
    have r := hb i hi
    change dot (x i) (coords a)=0 at q
    change dot (x i) (coords b)=0 at r
    simp [coords,dot] at q r ⊢
    linarith only [q,r]
  smul_mem' := by
    intro k a ha i hi
    have q := ha i hi
    change dot (x i) (coords a)=0 at q
    simp [coords,dot] at q ⊢
    linear_combination k*q

def rowMap {N : ℕ} (X : Fin N → Plane) : Vec 2 →L[ℝ] Vec N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 (fun i => dot (X i) (coords v))
    map_add' := by intro a b; ext i; simp [coords,dot]; ring
    map_smul' := by intro a b; ext i; simp [coords,dot]; ring }

/-- Fixed ambient coordinates at every stratum, using its true orthogonal
projector. This equivalent representation also covers a ray and the
zero-dimensional tangent at the origin. -/
def groupMap {N : ℕ} (x : Fin N → Plane) (g : Pattern N) : Vec 2 →L[ℝ] Vec N :=
  (rowMap (activeRows x g)).comp (tangentSpace x g).starProjection

theorem rowMap_apply {N : ℕ} (X : Fin N → Plane) (v : Vec 2) (i : Fin N) :
    rowMap X v i=dot (X i) (coords v) := by rfl

theorem force_inner {N : ℕ} (X : Fin N → Plane) (r : Fin N → ℝ) (e : Vec 2) :
    force X r (coords e) = (1/(N:ℝ))*⟪WithLp.toLp 2 r,rowMap X e⟫_ℝ := by
  simp only [force,PiLp.inner_apply,Real.inner_apply,rowMap_apply]

/-- One normalized Euclidean velocity identity for every training atom.
These equations use the same fixed operator for all neurons occupying the
same stratum at this time. -/
def AtomEquations {m N : ℕ} (c : ℝ) (B : Fin m → (Vec 2 →L[ℝ] Vec N)) (z v : State m)
    (r : Vec N) := ∀ j,
    v (j,0) = -(c/(N:ℝ))*⟪(B j).adjoint r,planeVec (hidden z j)⟫_ℝ ∧
    planeVec (hidden v j) = (-(c/(N:ℝ))*z (j,0)) • (B j).adjoint r

theorem live_atoms_ae {m N : ℕ} {z : ℝ → State m} {x : Fin N → Plane} {y : Fin N → ℝ}
    {c T : ℝ} (F : IsFlow x y c 1 T z) :
    ∀ᵐ t, t∈uIcc 0 T → AtomEquations c (fun j => groupMap x (pattern x (hidden (z t) j)))
      (z t) (curveVelocity z t) (WithLp.toLp 2 (residual x y c (z t))) := by
  filter_upwards [live_grouped_ae F] with t h
  intro ht j
  let g := pattern x (hidden (z t) j)
  let K := tangentSpace x g
  let w := planeVec (hidden (z t) j)
  let v := planeVec (hidden (curveVelocity z t) j)
  let r := residual x y c (z t)
  obtain ⟨htan,ha,he⟩ := h ht j
  have hw : w ∈ K := by
    change tangent x g (coords w)
    rw [show coords w=hidden (z t) j from coords_planeVec _]
    exact self_tangent _ _
  have hv : v ∈ K := by
    change tangent x g (coords v)
    rw [show coords v=hidden (curveVelocity z t) j from coords_planeVec _]
    exact htan
  have proj (e : Vec 2) : force (activeRows x g) r (coords (K.starProjection e)) =
      (1/(N:ℝ))*⟪(groupMap x g).adjoint (WithLp.toLp 2 r),e⟫_ℝ := by
    rw [force_inner,ContinuousLinearMap.adjoint_inner_left]
    rfl
  constructor
  · have q := proj w
    rw [K.starProjection_eq_self_iff.mpr hw,show coords w=hidden (z t) j from coords_planeVec _] at q
    change curveVelocity z t (j,0) = -(c/(N:ℝ))*⟪(groupMap x g).adjoint (WithLp.toLp 2 r),w⟫_ℝ
    change curveVelocity z t (j,0) = -c*force (activeRows x g) r (hidden (z t) j) at ha
    rw [ha,q]
    ring
  · apply ext_inner_right ℝ
    intro e
    change ⟪v,e⟫_ℝ=⟪(-(c/(N:ℝ))*z t (j,0)) • (groupMap x g).adjoint (WithLp.toLp 2 r),e⟫_ℝ
    have hdir := he (coords (K.starProjection e)) (K.starProjection_apply_mem e)
    rw [← K.starProjection_eq_self_iff.mpr hv, K.inner_starProjection_left_eq_right,
      inner_coords,show coords v=hidden (curveVelocity z t) j from coords_planeVec _, hdir,
      real_inner_smul_left,proj e]
    ring

theorem frozen_atoms_ae {m N : ℕ} {z : ℝ → State m} {X : Fin m → Fin N → Plane} {y : Fin N → ℝ}
    {c T : ℝ} (F : IsFrozenFlow X y c 1 T z) :
    ∀ᵐ t, t∈uIcc 0 T → AtomEquations c (fun j => rowMap (X j)) (z t) (curveVelocity z t)
      (WithLp.toLp 2 (bilResidual c X y (z t))) := by
  filter_upwards [frozen_grouped_ae F] with t h
  intro ht j
  obtain ⟨ha,he⟩ := h ht j
  constructor
  · have q := force_inner (X j) (bilResidual c X y (z t)) (planeVec (hidden (z t) j))
    rw [coords_planeVec,←ContinuousLinearMap.adjoint_inner_left] at q
    rw [ha,q]
    ring
  · apply ext_inner_right ℝ
    intro e
    rw [inner_coords,coords_planeVec,he,force_inner,←ContinuousLinearMap.adjoint_inner_left,
      real_inner_smul_left]
    ring


/-- Actual contribution and readout amplitude of one group of neurons. -/
def groupOutput {m N : ℕ} (s : Finset (Fin m)) (c : ℝ) (B : Vec 2 →L[ℝ] Vec N) (z : State m) :=
  B (c • ∑ j ∈ s, z (j,0) • planeVec (hidden z j))

def amplitude {m : ℕ} (s : Finset (Fin m)) (z : State m) := Real.sqrt (∑ j ∈ s, z (j,0)^2)
def speed {m : ℕ} (v : State m) := Real.sqrt (kinetic 1 v)

theorem groupOutput_mem {m N : ℕ} (s : Finset (Fin m)) (c : ℝ) (B : Vec 2 →L[ℝ] Vec N) (z : State m) :
    groupOutput s c B z ∈ B.range := ⟨_,rfl⟩

theorem speed_sq {m : ℕ} (v : State m) :
    (speed v)^2 = ∑ j, (v (j,0)^2+‖planeVec (hidden v j)‖^2) := by
  rw [speed,Real.sq_sqrt (by unfold kinetic rate; simp; positivity)]
  simp [kinetic,rate,Fintype.sum_prod_type,Fin.sum_univ_three,EuclideanSpace.real_norm_sq_eq,
    planeVec,hidden,Fin.sum_univ_two,add_assoc]

theorem group_rates_le {m : ℕ} (s : Finset (Fin m)) (v : State m) :
    (∑ j ∈ s,v (j,0)^2) ≤ (speed v)^2 ∧ (∑ j ∈ s, ‖planeVec (hidden v j)‖^2) ≤ (speed v)^2 := by
  rw [speed_sq,Finset.sum_add_distrib]
  have ha := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (f:=fun j => v (j,0)^2) (fun i _ _ => sq_nonneg _)
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (f:=fun j => ‖planeVec (hidden v j)‖^2) (fun i _ _ => sq_nonneg _)
  constructor
  · exact ha.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · exact hb.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Both gradient estimates follow by summing the individual velocity
identities on this group's actual neuron indices, allowing an empty group. -/
theorem group_estimates {m N : ℕ} (hN : 0<(N:ℝ)) (s : Finset (Fin m)) {c : ℝ}
    (X : Fin m → (Vec 2 →L[ℝ] Vec N)) (B : Vec 2 →L[ℝ] Vec N) (z v : State m) (r : Vec N)
    (eqs : AtomEquations c X z v r) (same : ∀ j∈s,X j=B) :
    |c| * amplitude s z*‖B.adjoint r‖ ≤ N*speed v ∧
    |⟪r,groupOutput s c B z⟫_ℝ| ≤ N*amplitude s z*speed v := by
  have sqA : (amplitude s z)^2 = ∑ j ∈ s, z (j,0)^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have bounds := group_rates_le s v
  have veq (j : Fin m) (hj : j∈s) : (c^2*‖B.adjoint r‖^2)*z (j,0)^2 =
      (N:ℝ)^2*‖planeVec (hidden v j)‖^2 := by
    have hv := (eqs j).2
    rw [same j hj] at hv
    rw [hv,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    field_simp
  have eb : (c^2*‖B.adjoint r‖^2)* (amplitude s z)^2 ≤ (N:ℝ)^2*(speed v)^2 := by
    rw [sqA,Finset.mul_sum]
    calc _ = ∑ j ∈ s, (N:ℝ)^2*‖planeVec (hidden v j)‖^2 := Finset.sum_congr rfl veq
         _ = (N:ℝ)^2*(∑ j∈s, ‖planeVec (hidden v j)‖^2) := (Finset.mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left bounds.2 (sq_nonneg _)
  constructor
  · apply le_of_sq_le_sq _ (show (0:ℝ) ≤ N*speed v from mul_nonneg hN.le (Real.sqrt_nonneg _))
    simpa only [mul_pow,sq_abs,mul_comm,mul_left_comm,mul_assoc] using eb
  · have ip : ⟪r,groupOutput s c B z⟫_ℝ = -(N:ℝ)*∑ j∈s,z (j,0)*v (j,0) := by
      rw [groupOutput,←B.adjoint_inner_left,real_inner_smul_right,inner_sum,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [real_inner_smul_right,(eqs j).1,same j hj]
      field_simp
    rw [ip,abs_mul,abs_neg,abs_of_pos hN,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hN.le
    calc |∑ j∈s,z (j,0)*v (j,0)| ≤ ∑ j∈s, |z (j,0)*v (j,0)| := Finset.abs_sum_le_sum_abs _ _
         _ = ∑ j∈s, |z (j,0)| * |v (j,0)| := by simp only [abs_mul]
         _ ≤ amplitude s z * Real.sqrt (∑ j∈s, v (j,0)^2) := by
           simpa only [amplitude,sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt s (fun j => |z (j,0)|) (fun j => |v (j,0)|)
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _,bounds.1⟩) (Real.sqrt_nonneg _)

/-- On a group where each hidden norm ≤ R, Cauchy-Schwarz yields the
linear-in-amplitude bound, including its exact square-root width factor. -/
theorem small_group_output {m N : ℕ} (s : Finset (Fin m)) (c R : ℝ) (hR : 0≤R)
    (B : Vec 2 →L[ℝ] Vec N) (z : State m) (hz : ∀ j∈s,‖planeVec (hidden z j)‖ ≤ R) :
    ‖groupOutput s c B z‖ ≤ (‖B‖*|c| * Real.sqrt (m:ℝ)*R)*amplitude s z := by
  have sq : (∑ j∈s,‖planeVec (hidden z j)‖^2) ≤ (m:ℝ)*R^2 := by
    calc _ ≤ ∑ _j∈s, R^2 := Finset.sum_le_sum (fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hz j hj) 2)
         _ = (s.card:ℝ)*R^2 := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.card ≤ m by simpa using s.card_le_univ)) (sq_nonneg _)
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun j => |z (j,0)|) (fun j => ‖planeVec (hidden z j)‖)
  simp only [sq_abs] at h
  have q := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hR] at q
  unfold groupOutput
  calc _ ≤ ‖B‖*‖c • ∑ j∈s, z (j,0) • planeVec (hidden z j)‖ := B.le_opNorm _
       _ = ‖B‖*(|c| * ‖∑ j∈s,z (j,0) • planeVec (hidden z j)‖) := by rw [norm_smul,Real.norm_eq_abs]
       _ ≤ ‖B‖*(|c| * (amplitude s z*(Real.sqrt (m:ℝ)*R))) := by
         gcongr
         exact (norm_sum_le ..).trans (by simpa only [norm_smul,Real.norm_eq_abs,amplitude] using
           (h.trans (mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg _))))
       _ = _ := by ring


/-- Finite sum over the exact fibers of the group assignment. -/
theorem sum_groupOutput {m N : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (label : Fin m → G) (c : ℝ) (B : G → (Vec 2 →L[ℝ] Vec N)) (z : State m) :
    (∑ g, groupOutput (Finset.univ.filter fun j => label j=g) c (B g) z) =
      ∑ j, c • z (j,0) • B (label j) (planeVec (hidden z j)) := by
  simp only [groupOutput,map_smul,map_sum,Finset.smul_sum]
  rw [← Finset.sum_fiberwise Finset.univ label
    (fun j => c • z (j,0) • B (label j) (planeVec (hidden z j)))]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

/-- At a live state, the sum of the actual stratum contributions is
exactly the network prediction. No smoothing of the model is involved. -/
theorem live_output_vec {m N : ℕ} (c : ℝ) (x : Fin N → Plane) (z : State m) :
    let label := fun j => pattern x (hidden z j)
    WithLp.toLp 2 (fun i => output c z (x i)) =
      ∑ g,groupOutput (Finset.univ.filter fun j => label j=g) c (groupMap x g) z := by
  dsimp only
  rw [sum_groupOutput]
  ext i
  rw [WithLp.ofLp_toLp,live_output]
  unfold bilOutput
  rw [Finset.mul_sum]
  change _=(((WithLp.linearEquiv 2 ℝ _).toLinearMap) (∑ j,
    c • z (j,0) • (groupMap x (pattern x (hidden z j))) (planeVec (hidden z j)))) i
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  let K := tangentSpace x (pattern x (hidden z j))
  have hk : planeVec (hidden z j) ∈ K := by
    change tangent x _ (coords (planeVec (hidden z j)))
    rw [coords_planeVec]
    exact self_tangent _ _
  simp [groupMap,K.starProjection_eq_self_iff.mpr hk,rowMap_apply,K]

theorem frozen_output_vec {m N : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (label : Fin m → G) (c : ℝ) (X : G → Fin N → Plane) (z : State m) :
    WithLp.toLp 2 (bilOutput c (fun j => X (label j)) z) =
      ∑ g, groupOutput (Finset.univ.filter fun j => label j=g) c (rowMap (X g)) z := by
  rw [sum_groupOutput]
  ext i
  rw [WithLp.ofLp_toLp,bilOutput,Finset.mul_sum]
  change _=(((WithLp.linearEquiv 2 ℝ _).toLinearMap) (∑ j,
    c • z (j,0) • (rowMap (X (label j))) (planeVec (hidden z j)))) i
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [rowMap_apply]

theorem small_neuron_radius {m : ℕ} (s : Finset (Fin m)) (z z₀ : State m)
    (hc : ∀ j,balance 1 z j=balance 1 z₀ j) (hs : amplitude s z≤1) :
    ∀ j∈s, ‖planeVec (hidden z j)‖ ≤ Real.sqrt (1+kinetic 1 z₀) := by
  intro j hj
  have normdot (w : Plane) : dot w w=‖planeVec w‖^2 := by
    rw [←real_inner_self_eq_norm_sq,inner_coords,coords_planeVec]
  have hh := hc j
  simp only [balance,div_one,normdot] at hh
  have ha : z (j,0)^2 ≤ (amplitude s z)^2 := by
    rw [amplitude,Real.sq_sqrt (show 0 ≤ ∑ i∈s,z (i,0)^2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (f:=fun j : Fin m => z (j,0)^2) (fun _ _ => sq_nonneg _) hj
  have sq := speed_sq z₀
  rw [speed,Real.sq_sqrt (by unfold kinetic rate;simp;positivity)] at sq
  have init := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun k : Fin m => z₀ (k,0)^2+‖planeVec (hidden z₀ k)‖^2)
    (fun _ _ => by positivity) (Finset.mem_univ j)
  rw [←sq] at init
  apply Real.le_sqrt_of_sq_le
  have ha0 : 0≤amplitude s z := Real.sqrt_nonneg _
  have ha1 : (amplitude s z)^2 ≤ 1 := by simpa using pow_le_pow_left₀ ha0 hs 2
  linarith [sq_nonneg (z₀ (j,0))]


/-- True gradient of the everywhere-smooth bilinear least-squares loss. -/
theorem frozen_loss_direction {m N : ℕ} (X : Fin m → Fin N → Plane) (y : Fin N → ℝ) (c : ℝ)
    (z v : State m) :
    fderiv ℝ (fun q => loss (bilResidual c X y q)) z v =
      pair (gradient (fun i => bilRow c (fun j => X j i) z) (bilResidual c X y z)) v := by
  let path (t : ℝ) := z+t • v
  let L := fun q => loss (bilResidual c X y q)
  have hL : DifferentiableAt ℝ L z := by unfold L loss bilResidual bilOutput dot hidden; fun_prop
  have hp : HasDerivAt path v 0 := by
    simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have p0 : path 0=z := by simp [path]
  have hc (p : Coord m) : HasDerivAt (fun t => path t p) (v p) 0 := by
    simpa [path,Pi.smul_apply] using (HasDerivAt.const_add (z p) ((hasDerivAt_id (0:ℝ)).mul_const (v p)))
  have hb (i : Fin N) := (bilOutput_deriv c X i hc).sub_const (y i)
  have chain := (HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => (hb i).pow 2).const_mul (1/(2*(N:ℝ)))
  have hzd : HasFDerivAt L (fderiv ℝ L z) (path 0) := p0 ▸ hL.hasFDerivAt
  have actual := (hzd.comp_hasDerivAt 0 hp).unique chain
  change fderiv ℝ L z v=_
  rw [actual,adjoint]
  simp only [p0,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [bilResidual]
  ring

def frozenGradient {m N : ℕ} (X : Fin m → Fin N → Plane) (y : Fin N → ℝ) (c τ : ℝ)
    (z : State m) : State m := fun p =>
  -(rate τ p)*fderiv ℝ (fun q => loss (bilResidual c X y q)) z (Pi.single p 1)

theorem frozenGradient_eq {m N : ℕ} (X : Fin m → Fin N → Plane) (y : Fin N → ℝ) (c τ : ℝ)
    (z : State m) : frozenGradient X y c τ z =
      velocity τ (fun i => bilRow c (fun j => X j i) z) (bilResidual c X y z) := by
  ext p
  simp [frozenGradient,frozen_loss_direction,velocity,pair,Pi.single_apply]

/-- Every essential Clarke selection for a fixed mask has the smooth
bilinear field along the full-measure set of differentiability times. -/
theorem frozen_of_essential {m N : ℕ} {z : ℝ → State m} {X : Fin m → Fin N → Plane}
    {y : Fin N → ℝ} {c τ T : ℝ}
    (ac : ∀ p, AbsolutelyContinuousOnInterval (fun t => z t p) 0 T)
    (h : ∀ᵐ t, t∈uIcc 0 T → curveVelocity z t ∈
      CirclePathSelection.essentialGradientHull (frozenGradient X y c τ) (z t)) :
    IsFrozenFlow X y c τ T z := by
  let G := frozenGradient X y c τ
  have cont : Continuous G := by
    change Continuous (frozenGradient X y c τ)
    simp_rw [funext (frozenGradient_eq X y c τ)]
    unfold velocity gradient bilRow bilResidual bilOutput dot hidden
    fun_prop
  have hull (w : State m) : CirclePathSelection.essentialGradientHull G w ⊆ {G w} := by
    intro d hd
    simp only [CirclePathSelection.essentialGradientHull,mem_iInter] at hd
    apply convexHull_min _ (convex_singleton (G w)) (hd ∅ (by simp))
    rintro u hu
    have cs : IsClosed {p : State m × State m | p.2=G p.1} := isClosed_eq continuous_snd (cont.comp continuous_fst)
    exact closure_minimal (fun _ h => by obtain ⟨q,_,rfl⟩ := h; rfl) cs hu
  refine ⟨ac,?_⟩
  have hd : ∀ᵐ t, ∀ p, t∈uIcc 0 T → DifferentiableAt ℝ (fun s => z s p) t :=
    ae_all_iff.mpr fun p => (ac p).ae_differentiableAt
  filter_upwards [hd,h] with t hder ht
  intro hm p
  have eq : curveVelocity z t=frozenGradient X y c τ (z t) := hull _ (ht hm)
  rw [frozenGradient_eq] at eq
  have hp : HasDerivAt (fun s => z s p) (curveVelocity z t p) t := (hder p hm).hasDerivAt
  rwa [eq] at hp


def fiber {G : Type*} [DecidableEq G] {m : ℕ} (label : Fin m → G) (g : G) :=
  Finset.univ.filter fun j => label j=g

def widthScale (m : ℕ) := 1/Real.sqrt (m:ℝ)

def mapCap {G : Type*} [Fintype G] {N : ℕ} (B : G → (Vec 2 →L[ℝ] Vec N)) := 1+∑ g,‖B g‖

/-- The constants in the projection interface are polynomial in the initial
data and the width. The operator cap depends only on the finite grid family. -/
theorem groupBounds {m N : ℕ} {G : Type*} [Fintype G] [DecidableEq G] (hm : 0<m) (hN : 0<N)
    (label : Fin m → G) (B : G → (Vec 2 →L[ℝ] Vec N)) (z z₀ v : State m) (r : Vec N)
    (eqs : AtomEquations (widthScale m) (fun j => B (label j)) z v r)
    (hc : ∀ j,balance 1 z j=balance 1 z₀ j) :
    CircleStrataProjection.GroupBounds B (fun g => groupOutput (fiber label g) (widthScale m) (B g) z)
      (fun g => amplitude (fiber label g) z) r ((N:ℝ)*Real.sqrt (m:ℝ))
      (mapCap B*Real.sqrt (1+kinetic 1 z₀)) N (speed v) := by
  have hm' : 0<Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hp : 0<widthScale m := one_div_pos.mpr hm'
  have hcancel : |widthScale m| * Real.sqrt (m:ℝ) = 1 := by
    rw [abs_of_pos hp,widthScale,one_div,inv_mul_cancel₀ hm'.ne']
  have bounds g := group_estimates (by exact_mod_cast hN : 0<(N:ℝ)) (fiber label g)
    (fun j => B (label j)) (B g) z v r eqs
    (fun j hj => congrArg B (Finset.mem_filter.mp hj).2)
  refine ⟨fun _ => Real.sqrt_nonneg _,fun g => groupOutput_mem _ _ _ _,?_,fun g => (bounds g).2,?_⟩
  · intro g
    calc _ = (|widthScale m| * amplitude (fiber label g) z*‖(B g).adjoint r‖)*Real.sqrt (m:ℝ) := by
              rw [show ∀ (q a b d : ℝ), q*a*b*d=(q*d)*(a*b) by intros;ring,hcancel,one_mul]
         _ ≤ ((N:ℝ)*speed v)*Real.sqrt (m:ℝ) := mul_le_mul_of_nonneg_right (bounds g).1 hm'.le
         _ = _ := by ring
  · intro g ha
    have b := small_group_output (fiber label g) (widthScale m) _ (Real.sqrt_nonneg _) (B g) z
      (small_neuron_radius _ z z₀ hc ha)
    have hB : ‖B g‖ ≤ mapCap B := by
      have sub := Finset.single_le_sum (s:=Finset.univ) (f:=fun h => ‖B h‖)
        (fun h _ => norm_nonneg _) (Finset.mem_univ g)
      unfold mapCap
      linarith
    rw [mul_assoc ‖B g‖,hcancel,mul_one] at b
    exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- Live ReLU on normalized hidden coordinates. The grid residual is
f−y and the same finite set of pattern operators applies at every instant.
All a.e. statements occur on the training interval even when gates slide. -/
theorem live_bounds_ae {m N : ℕ} (hm : 0<m) (hN : 0<N) {z : ℝ → State m} {x : Fin N → Plane}
    {y : Fin N → ℝ} {T : ℝ} (F : IsFlow x y (widthScale m) 1 T z) :
    ∀ᵐ t, t∈uIcc 0 T →
    let r := WithLp.toLp 2 (residual x y (widthScale m) (z t))
    let label := fun j => pattern x (hidden (z t) j)
    let out := fun g => groupOutput (fiber label g) (widthScale m) (groupMap x g) (z t)
    r+WithLp.toLp 2 y=∑ g,out g ∧
    CircleStrataProjection.GroupBounds (groupMap x) out (fun g => amplitude (fiber label g) (z t))
      r ((N:ℝ)*Real.sqrt (m:ℝ)) (mapCap (groupMap x)*Real.sqrt (1+kinetic 1 (z 0))) N
      (speed (curveVelocity z t)) := by
  filter_upwards [live_atoms_ae F] with t ht
  intro h
  constructor
  · simp only [fiber]
    rw [← live_output_vec]
    ext i
    simp [CircleFlowPath.residual]
  · exact groupBounds hm hN _ (groupMap x) (z t) (z 0) _ _ (ht h) (live_balance (by norm_num) F t h)

/-- Arbitrary fixed masks (one assigned type per neuron), with the same
Euclidean residual, scale, and kinetic speed as in live_bounds_ae. -/
theorem frozen_bounds_ae {m N : ℕ} {G : Type*} [Fintype G] [DecidableEq G] (hm : 0<m) (hN : 0<N)
    (label : Fin m → G) (X : G → Fin N → Plane) {z : ℝ → State m} {y : Fin N → ℝ} {T : ℝ}
    (F : IsFrozenFlow (fun j => X (label j)) y (widthScale m) 1 T z) :
    ∀ᵐ t, t∈uIcc 0 T →
    let r := WithLp.toLp 2 (bilResidual (widthScale m) (fun j => X (label j)) y (z t))
    let B := fun g => rowMap (X g)
    let out := fun g => groupOutput (fiber label g) (widthScale m) (B g) (z t)
    r+WithLp.toLp 2 y=∑ g,out g ∧
    CircleStrataProjection.GroupBounds B out (fun g => amplitude (fiber label g) (z t))
      r ((N:ℝ)*Real.sqrt (m:ℝ)) (mapCap B*Real.sqrt (1+kinetic 1 (z 0))) N
      (speed (curveVelocity z t)) := by
  filter_upwards [frozen_atoms_ae F] with t ht
  intro h
  constructor
  · simp only [fiber]
    rw [← frozen_output_vec]
    ext i
    simp [bilResidual]
  · exact groupBounds hm hN _ (fun g => rowMap (X g)) (z t) (z 0) _ _ (ht h)
      (frozen_balance (by norm_num) F t h)

/-- Absolute continuity of the frozen training loss on every finite flow interval. -/
theorem frozen_loss_ac {m N : ℕ} {z : ℝ → State m} {X : Fin m → Fin N → Plane}
    {y : Fin N → ℝ} {c τ T : ℝ} (F : IsFrozenFlow X y c τ T z) :
    AbsolutelyContinuousOnInterval (fun t => loss (bilResidual c X y (z t))) 0 T := by
  have out (i : Fin N) : AbsolutelyContinuousOnInterval (fun t => bilOutput c X (z t) i) 0 T := by
    apply AbsolutelyContinuousOnInterval.const_mul
    apply acsum
    intro j _
    exact (F.ac (j,0)).fun_mul (((F.ac (j,1)).const_mul _).fun_add ((F.ac (j,2)).const_mul _))
  have res (i : Fin N) : AbsolutelyContinuousOnInterval (fun t => bilResidual c X y (z t) i) 0 T :=
    (out i).fun_sub (show ContDiff ℝ 1 (fun _ : ℝ => y i) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  apply AbsolutelyContinuousOnInterval.const_mul
  apply acsum
  intro i _
  simpa only [pow_two] using (res i).fun_mul (res i)

end CircleStrataDynamics
