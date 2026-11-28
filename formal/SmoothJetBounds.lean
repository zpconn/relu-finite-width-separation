module
public import MirrorParity
import all MirrorParity
import all CircleEscape
import Mathlib.Tactic

/-! Polynomial spatial derivative bounds for the true tangent atom and the
actual gradient field. Constants are uniform over the query directions,
training masks, residual and initial neuron. -/
public section
noncomputable section
open Real Set MirrorParity
namespace CircleSmoothJets

/-- A uniform scalar jet bound and bounded physical input coordinates. -/
structure SiteBounds (D : ℝ) (s : Site) : Prop where
  x1 : |s.x.1| ≤ 1
  x2 : |s.x.2| ≤ 1
  zero : |s.act 0| ≤ D
  d1 : ∀ z, |deriv s.act z| ≤ D
  d2 : ∀ z, |deriv (deriv s.act) z| ≤ D
  d3 : ∀ z, |deriv (deriv (deriv s.act)) z| ≤ D

theorem frozen_bounds {D g : ℝ} {x : Plane} (hD : 1≤D) (hg : |g|≤1)
    (h1 : |x.1|≤1) (h2 : |x.2|≤1) : SiteBounds D (frozenSite g x) := by
  refine ⟨h1,h2,?_,?_,?_,?_⟩ <;> simp [frozenSite] <;> linarith

theorem smooth_bounds {D : ℝ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 3 σ) {x : Plane}
    (h1 : |x.1|≤1) (h2 : |x.2|≤1) (h0 : |σ 0|≤D) (h' : ∀ z, |deriv σ z|≤D)
    (h'' : ∀ z, |deriv (deriv σ) z|≤D) (h''' : ∀ z, |deriv (deriv (deriv σ)) z|≤D) :
    SiteBounds D (smoothSite σ hσ x) := ⟨h1,h2,h0,h',h'',h'''⟩

theorem angle_coordinates (t : ℝ) : |(anglePoint t).1|≤1 ∧ |(anglePoint t).2|≤1 :=
  ⟨abs_cos_le_one t,abs_sin_le_one t⟩

theorem grid_coordinates {N : ℕ} (i : Fin N) : |(circleGrid N i).1|≤1 ∧ |(circleGrid N i).2|≤1 :=
  by simpa only [circleGrid,CircleEscape.gridPoint,anglePoint] using angle_coordinates ((2*π/N)*(i:ℕ))

theorem global_frozen_bounds {D : ℝ} (hD : 1≤D) (w x : Plane)
    (hx : |x.1|≤1 ∧ |x.2|≤1) : SiteBounds D (globalFrozen w x) :=
  frozen_bounds hD (by split <;> norm_num) hx.1 hx.2

private def rad (p q : Param) := 1+‖p‖+‖q‖

private theorem rad_one (p q : Param) : 1 ≤ rad p q := by unfold rad; linarith [norm_nonneg p,norm_nonneg q]
private theorem rad_swap (p q : Param) : rad q p = rad p q := by unfold rad; ring

/-- Uniform polynomial growth and a weighted global increment bound for an
entire family indexed by Ω. The coefficient is independent of that index. -/
private def Control {Ω : Type*} (d : ℕ) (f : Ω → Param → ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ e p q, |f e p|≤C*rad p q^d ∧
    |f e p-f e q| ≤ C*rad p q^d*‖p-q‖

private theorem control_const {Ω : Type*} {f : Ω → ℝ} {B : ℝ}
    (hB : 0≤B) (h : ∀ e, |f e|≤B) : Control 0 (fun e _ => f e) :=
  ⟨B,hB,fun e p q => by simp only [pow_zero,mul_one,sub_self,abs_zero]; exact ⟨h e,mul_nonneg hB (norm_nonneg _)⟩⟩

private theorem control_scalar {Ω : Type*} (x : ℝ) : Control 0 (fun (_ : Ω) _ => x) :=
  control_const (abs_nonneg x) (fun _ => le_rfl)

private theorem Control.up {Ω : Type*} {d d' : ℕ} {f : Ω → Param → ℝ} (hf : Control d f)
    (h : d≤d') : Control d' f := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,fun e p q => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (rad_one p q) h) hC
  exact ⟨(hf e p q).1.trans hh,(hf e p q).2.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))⟩

private theorem Control.add {Ω : Type*} {d : ℕ} {f g : Ω → Param → ℝ} (hf : Control d f)
    (hg : Control d g) : Control d (fun e p => f e p+g e p) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨C+B,add_nonneg hC hB,fun e p q => ?_⟩
  constructor
  · exact (abs_add_le _ _).trans ((add_le_add (hf e p q).1 (hg e p q).1).trans_eq (by ring))
  · rw [show f e p+g e p-(f e q+g e q)=(f e p-f e q)+(g e p-g e q) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hf e p q).2 (hg e p q).2).trans_eq (by ring))

private theorem Control.mul {Ω : Type*} {d k : ℕ} {f g : Ω → Param → ℝ} (hf : Control d f)
    (hg : Control k g) : Control (d+k) (fun e p => f e p*g e p) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨2*(C*B),by positivity,fun e p q => ?_⟩
  have hgq := (hg e q p).1
  rw [rad_swap p q] at hgq
  have hr : 0≤rad p q := (by norm_num : (0:ℝ)≤1).trans (rad_one _ _)
  constructor
  · rw [abs_mul,pow_add]
    have hh := mul_le_mul (hf e p q).1 (hg e p q).1 (abs_nonneg _) (by positivity)
    nlinarith only [hh,mul_nonneg (mul_nonneg hC hB) (mul_nonneg (pow_nonneg hr d) (pow_nonneg hr k))]
  · rw [show f e p*g e p-f e q*g e q=f e p*(g e p-g e q)+(f e p-f e q)*g e q by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,pow_add]
    have hh := add_le_add
      (mul_le_mul (hf e p q).1 (hg e p q).2 (abs_nonneg _) (by positivity))
      (mul_le_mul (hf e p q).2 hgq (abs_nonneg _) (by positivity))
    exact hh.trans_eq (by ring)

private theorem control_sum {Ω : Type*} {N d : ℕ} {f : Fin N → Ω → Param → ℝ}
    (hf : ∀ i, Control d (f i)) : Control d (fun e p => ∑ i, f i e p) := by
  have hh (s : Finset (Fin N)) : Control d (fun e p => ∑ i ∈ s, f i e p) := by
    induction s using Finset.induction_on with
    | empty => simpa using (control_scalar (Ω:=Ω) 0).up (Nat.zero_le d)
    | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih
  exact hh Finset.univ

private theorem proj (p : Param) : |p.1|≤‖p‖ ∧ |p.2.1|≤‖p‖ ∧ |p.2.2|≤‖p‖ := by
  change ‖p.1‖≤max ‖p.1‖ ‖p.2‖ ∧ ‖p.2.1‖≤max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) ∧
    ‖p.2.2‖≤max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖)
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

private theorem control_readout {Ω : Type*} : Control 1 (fun (_ : Ω) (p : Param) => p.1) := by
  refine ⟨1,by norm_num,fun e p q => ?_⟩
  simp only [one_mul,pow_one]
  exact ⟨(proj p).1.trans (by unfold rad; linarith [norm_nonneg q]),
    ((proj (p-q)).1).trans (le_mul_of_one_le_left (norm_nonneg _) (rad_one _ _))⟩

private theorem preactivation {D : ℝ} {u : Site} (h : SiteBounds D u) (p : Param) :
    |dot p.2 u.x| ≤ 2*‖p‖ := by
  unfold dot
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have b := mul_le_mul h.x1 (proj p).2.1 (abs_nonneg _) (by norm_num)
  have c := mul_le_mul h.x2 (proj p).2.2 (abs_nonneg _) (by norm_num)
  linarith

private theorem preactivation_diff {D : ℝ} {u : Site} (h : SiteBounds D u) (p q : Param) :
    |dot p.2 u.x-dot q.2 u.x|≤2*‖p-q‖ := by
  convert preactivation h (p-q) using 2
  unfold dot
  dsimp
  ring

private theorem deriv_lip {f : ℝ → ℝ} {D : ℝ} (hf : Differentiable ℝ f) (h : ∀ z, |deriv f z|≤D)
    (a b : ℝ) : |f a-f b|≤D*|a-b| :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf x)
    (fun x _ => h x) (mem_univ b) (mem_univ a)

private theorem control_val {Ω : Type*} {D : ℝ} {u : Ω → Site} (hD : 1≤D)
    (h : ∀ e, SiteBounds D (u e)) : Control 1 (fun e p => val (u e) p.2) := by
  refine ⟨3*D,by linarith, fun e p q => ?_⟩
  let v := u e
  have hl := deriv_lip (v.smooth.differentiable (by decide)) (h e).d1
  have b := hl (dot p.2 v.x) 0
  have d := hl (dot p.2 v.x) (dot q.2 v.x)
  have hd : 0≤D := by linarith
  have h1 := abs_sub_le (v.act (dot p.2 v.x)) (v.act 0) 0
  simp only [sub_zero] at b h1
  change |v.act (dot p.2 v.x)| ≤ _ ∧ _ ≤ _
  have vD := (h e).zero
  change |v.act 0|≤D at vD
  simp only [pow_one]
  unfold rad
  constructor
  · nlinarith only [h1,b,vD,mul_le_mul_of_nonneg_left (preactivation (h e) p) hd,
      mul_nonneg hd (norm_nonneg p),mul_nonneg hd (norm_nonneg q),hd]
  · have hh := d.trans (mul_le_mul_of_nonneg_left (preactivation_diff (h e) p q) hd)
    apply hh.trans
    have hrad := rad_one p q
    have hbound : 2*D ≤3*D*rad p q := by nlinarith [mul_le_mul_of_nonneg_left hrad hd]
    exact (show D*(2*‖p-q‖)=2*D*‖p-q‖ by ring).le.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

private theorem control_bounded_comp {Ω : Type*} {D : ℝ} {u : Ω → Site} (hD : 1≤D)
    (h : ∀ e, SiteBounds D (u e)) (g : Ω → ℝ → ℝ)
    (b : ∀ e z, |g e z|≤D) (dg : ∀ e, Differentiable ℝ (g e))
    (db : ∀ e z, |deriv (g e) z|≤D) :
    Control 0 (fun e p => g e (dot p.2 (u e).x)) := by
  refine ⟨2*D,by linarith,fun e p q => ?_⟩
  simp only [pow_zero,mul_one]
  constructor
  · linarith [b e (dot p.2 (u e).x)]
  · have hh := deriv_lip (dg e) (db e) (dot p.2 (u e).x) (dot q.2 (u e).x)
    exact hh.trans ((mul_le_mul_of_nonneg_left (preactivation_diff (h e) p q) (by linarith : 0≤D)).trans_eq (by ring))

private def curvature (s : Site) (p : Param) := deriv (deriv s.act) (dot p.2 s.x)

private theorem slope_diff (u : Site) : Differentiable ℝ (deriv u.act) :=
  (u.smooth.deriv' : ContDiff ℝ 2 (deriv u.act)).differentiable (by decide)

private theorem control_slope {Ω : Type*} {D : ℝ} {u : Ω → Site} (hD : 1≤D)
    (h : ∀ e, SiteBounds D (u e)) : Control 0 (fun e p => MirrorParity.slope (u e) p.2) :=
  control_bounded_comp hD h (fun e => deriv (u e).act) (fun e => (h e).d1) (fun e => slope_diff (u e)) (fun e => (h e).d2)

private theorem control_curvature {Ω : Type*} {D : ℝ} {u : Ω → Site} (hD : 1≤D)
    (h : ∀ e, SiteBounds D (u e)) : Control 0 (fun e p => curvature (u e) p) :=
  control_bounded_comp hD h (fun e => deriv (deriv (u e).act)) (fun e => (h e).d2)
    (fun e => (((u e).smooth.deriv' : ContDiff ℝ 2 (deriv (u e).act)).deriv' :
      ContDiff ℝ 1 (deriv (deriv (u e).act))).differentiable (by decide)) (fun e => (h e).d3)

private structure Data (N : ℕ) (D : ℝ) where
  u : Site
  v : Site
  x : Fin N → Site
  r : Fin N → ℝ
  hu : SiteBounds D u
  hv : SiteBounds D v
  hx : ∀ i, SiteBounds D (x i)
  hr : ‖r‖≤1

private theorem control_x {Ω : Type*} {D : ℝ} {u : Ω → Site} (h : ∀ e, SiteBounds D (u e)) :
    Control 0 (fun e _ => (u e).x.1) ∧ Control 0 (fun e _ => (u e).x.2) :=
  ⟨control_const (by norm_num) (fun e => (h e).x1),control_const (by norm_num) (fun e => (h e).x2)⟩

private theorem control_dir_dot {Ω : Type*} {d : ℕ} {D : ℝ} {u : Ω → Site} (h : ∀ e, SiteBounds D (u e))
    {w : Ω → Param → Plane} (hw1 : Control d (fun e p => (w e p).1))
    (hw2 : Control d (fun e p => (w e p).2)) :
    Control d (fun e p => dot (w e p) (u e).x) := by
  obtain ⟨hx,hy⟩ := control_x h
  simpa only [Nat.zero_add,dot] using (hx.mul hw1).add (hy.mul hw2)

private def force {N D} (τ : ℝ) (e : Data N D) (p : Param) := field τ e.r e.x p

private theorem force_controls (N : ℕ) (τ D : ℝ) (hD : 1≤D) :
    Control 1 (fun (e : Data N D) p => (force τ e p).1) ∧
    Control 1 (fun (e : Data N D) p => (force τ e p).2.1) ∧
    Control 1 (fun (e : Data N D) p => (force τ e p).2.2) := by
  have r (i : Fin N) : Control 0 (fun (e : Data N D) _ => e.r i) :=
    control_const (by norm_num) (fun e => (norm_le_pi_norm e.r i).trans e.hr)
  have sx (i : Fin N) := control_x (fun (e : Data N D) => e.hx i)
  have sl (i : Fin N) := control_slope hD (fun (e : Data N D) => e.hx i)
  have v (i : Fin N) := control_val hD (fun (e : Data N D) => e.hx i)
  let scale := (control_scalar (Ω:=Data N D) (-(τ/(N:ℝ)))).mul control_readout
  exact ⟨(control_scalar (-(1/(N:ℝ)))).mul (control_sum (fun i => (r i).mul (v i))),
    scale.mul (control_sum (fun i => ((r i).mul (sl i)).mul (sx i).1)),
    scale.mul (control_sum (fun i => ((r i).mul (sl i)).mul (sx i).2))⟩

private def ratePart (τ : ℝ) (u v : Site) (p : Param) :=
  τ*p.1^2*dot u.x v.x

private def directional (τ : ℝ) (u v : Site) (p d : Param) :=
  (MirrorParity.slope u p.2*dot d.2 u.x*val v p.2+
    val u p.2*(MirrorParity.slope v p.2*dot d.2 v.x))+
    (τ*2*p.1*d.1*dot u.x v.x)*(MirrorParity.slope u p.2*MirrorParity.slope v p.2)+
    ratePart τ u v p*(curvature u p*dot d.2 u.x*MirrorParity.slope v p.2+
      MirrorParity.slope u p.2*(curvature v p*dot d.2 v.x))

private theorem directional_eq (τ : ℝ) (u v : Site) (p d : Param) :
    fderiv ℝ (kernel τ u v) p d = directional τ u v p d := by
  let curve := fun t : ℝ => p+t • d
  have cp : curve 0 = p := by simp [curve]
  have path : HasDerivAt curve d 0 := by
    simpa [curve] using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add p
  have pre (u : Site) : HasDerivAt (fun t => dot (curve t).2 u.x) (dot d.2 u.x) 0 := by
    convert ((hasDerivAt_id (0:ℝ)).mul_const (dot d.2 u.x)).const_add (dot p.2 u.x) using 1
    · funext t; dsimp [curve,dot]; ring
    · simp
  have value (u : Site) : HasDerivAt (fun t => val u (curve t).2) (MirrorParity.slope u p.2*dot d.2 u.x) 0 := by
    have hh := ((u.smooth.differentiable (by decide)) _).hasDerivAt.comp 0 (pre u)
    simpa only [Function.comp_def,cp,val,MirrorParity.slope] using! hh
  have deriv1 (u : Site) : HasDerivAt (fun t => MirrorParity.slope u (curve t).2) (curvature u p*dot d.2 u.x) 0 := by
    have hh := (slope_diff u _).hasDerivAt.comp 0 (pre u)
    simpa only [Function.comp_def,cp,curvature,MirrorParity.slope] using! hh
  have a : HasDerivAt (fun t => (curve t).1) d.1 0 := by
    simpa [curve] using ((hasDerivAt_id (0:ℝ)).mul_const d.1).const_add p.1
  have h := ((value u).mul (value v)).add
    (((((a.pow 2).const_mul τ).mul (deriv1 u)).mul (deriv1 v)).mul_const (dot u.x v.x))
  have h' := ((kernel_differentiable τ u v (curve 0)).hasFDerivAt.comp_hasDerivAt 0 path)
  have hh : HasDerivAt (kernel τ u v ∘ curve) (directional τ u v p d) 0 := by
    apply h.congr_deriv
    simp only [Pi.pow_apply,Pi.mul_apply,cp,directional,ratePart,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  simpa only [cp] using h'.unique hh

private theorem atom_controls (N : ℕ) (τ D : ℝ) (hD : 1≤D) :
    Control 2 (fun (e : Data N D) p => kernel τ e.u e.v p) ∧
      Control 3 (fun (e : Data N D) p => drift τ e.u e.v e.x (e.r,p)) := by
  have su := control_slope hD (fun e : Data N D => e.hu)
  have sv := control_slope hD (fun e : Data N D => e.hv)
  have vu := control_val hD (fun e : Data N D => e.hu)
  have vv := control_val hD (fun e : Data N D => e.hv)
  have cu := control_curvature hD (fun e : Data N D => e.hu)
  have cv := control_curvature hD (fun e : Data N D => e.hv)
  obtain ⟨dx,dy⟩ := control_x (fun e : Data N D => e.hu)
  have uv := control_dir_dot (fun e : Data N D => e.hv) dx dy
  have ar := control_readout (Ω:=Data N D)
  have ar2 := ar.mul ar
  obtain ⟨fa,fx,fy⟩ := force_controls N τ D hD
  have wu := control_dir_dot (w:=fun e p => (force τ e p).2) (fun e : Data N D => e.hu) fx fy
  have wv := control_dir_dot (w:=fun e p => (force τ e p).2) (fun e : Data N D => e.hv) fx fy
  have rate := control_scalar (Ω:=Data N D) τ
  constructor
  · simpa only [kernel,pow_two] using (vu.mul vv).add ((((rate.mul ar2).mul su).mul sv).mul uv)
  · simp_rw [drift,directional_eq]
    have first := ((su.mul wu).mul vv).add (vu.mul (sv.mul wv))
    have second := (((((rate.mul (control_scalar 2)).mul ar).mul fa).mul uv).mul (su.mul sv))
    have third := ((rate.mul ar2).mul uv).mul (((cu.mul wu).mul sv).add (su.mul (cv.mul wv)))
    simpa only [force,directional,ratePart,pow_two] using
      (((first.add second).up (by decide : 2≤3)).add third)

private theorem field_scale {N : ℕ} (τ h : ℝ) (x : Fin N → Site) (z : Fin N → ℝ) (p : Param) :
    field τ (h • z) x p = h • field τ z x p := by
  ext <;> simp only [field,Pi.smul_apply,smul_eq_mul,Prod.smul_fst,Prod.smul_snd,
    mul_assoc,←Finset.mul_sum] <;> ring

/-- Uniform polynomial estimates for the actual field, tangent kernel, and
kernel drift. The residual norm is the grid sup norm. -/
theorem uniform_site_bounds (N : ℕ) (τ D : ℝ) (hD : 1≤D) :
    ∃ A B K : ℝ, 0≤A ∧ 0≤B ∧ 0≤K ∧
      ∀ (u v : Site) (x : Fin N → Site), SiteBounds D u → SiteBounds D v →
      (∀ i, SiteBounds D (x i)) → ∀ (r : Fin N → ℝ) (p q : Param),
      ‖field τ r x p‖ ≤ A*‖r‖*(1+‖p‖) ∧
      |drift τ u v x (r,p)-drift τ u v x (r,q)| ≤ B*‖r‖*(1+‖p‖+‖q‖)^3*‖p-q‖ ∧
      |kernel τ u v p-kernel τ u v q|≤K*(1+‖p‖+‖q‖)^2*‖p-q‖ ∧
      |kernel τ u v p| ≤ K*(1+‖p‖)^2 := by
  obtain ⟨⟨a,ha,a'⟩,⟨b,hb,b'⟩,⟨c,hc,c'⟩⟩ := force_controls N τ D hD
  obtain ⟨⟨K,hK,K'⟩,⟨B,hB,B'⟩⟩ := atom_controls N τ D hD
  refine ⟨a+b+c,B,K,by positivity,hB,hK,?_⟩
  intro u v x hu hv hx r p q
  let z := ‖r‖⁻¹ • r
  have hz : ‖z‖≤1 := by
    by_cases hr : r=0
    · simp [z,hr]
    · simp [z,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
  have eq : ‖r‖ • z = r := by
    by_cases hr : r=0
    · simp [z,hr]
    · simp [z,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr)]
  let e : Data N D := ⟨u,v,x,z,hu,hv,hx,hz⟩
  have ar := (a' e p 0).1
  have br := (b' e p 0).1
  have cr := (c' e p 0).1
  simp only [rad,norm_zero,add_zero,pow_one] at ar br cr
  have F : ‖force τ e p‖ ≤ (a+b+c)*(1+‖p‖) := by
    change max |(force τ e p).1| (max |(force τ e p).2.1| |(force τ e p).2.2|) ≤ _
    have h : 0≤1+‖p‖ := by positivity
    exact max_le (ar.trans (mul_le_mul_of_nonneg_right (by linarith) h))
      (max_le (br.trans (mul_le_mul_of_nonneg_right (by linarith) h))
        (cr.trans (mul_le_mul_of_nonneg_right (by linarith) h)))
  have ds (p : Param) : drift τ u v x (r,p)=‖r‖*drift τ u v x (z,p) := by
    unfold drift
    rw [show field τ r x p=‖r‖ • field τ z x p from (congrArg (fun r' => field τ r' x p) eq.symm).trans (field_scale τ ‖r‖ x z p),map_smul,smul_eq_mul]
  have raw := (B' e p q).2
  refine ⟨?_,?_,(K' e p q).2,?_⟩
  · rw [show field τ r x p=‖r‖ • force τ e p from (congrArg (fun r' => field τ r' x p) eq.symm).trans (field_scale τ ‖r‖ x z p),norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg r)]
    exact (mul_le_mul_of_nonneg_left F (norm_nonneg r)).trans_eq (by ring)
  · rw [ds p,ds q,←mul_sub,abs_mul,abs_of_nonneg (norm_nonneg r)]
    exact (mul_le_mul_of_nonneg_left raw (norm_nonneg r)).trans_eq (by unfold rad;ring)
  · simpa only [rad,norm_zero,add_zero] using (K' e p 0).1

end CircleSmoothJets
