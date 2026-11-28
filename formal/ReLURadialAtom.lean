module
public import ReLUBulk
public import ReLURadialMajorant
public import CircleMeanDynamics
import all CircleMeanDynamics
import all CircleTangentDrift
import all CircleEscapeBridge
import all MirrorParity
import all ReLURadialMajorant
import Mathlib.Tactic

/-! The actual angularly averaged tangent atom of a live ReLU neuron. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter CircleFlowPath MirrorParity
open CircleFiniteWidth.ReLUTubeProbability
namespace CircleFiniteWidth.ReLURadialAtom

/-- The live angular atom with an admissible training gate. At zero hidden
weight the canonical query gate vanishes and totalized division gives zero. -/
def radialAtom (τ : ℝ) (x : Plane) (g : ℝ) (p : Param) : ℝ :=
  (hiddenRadius p.2 * max (dot p.2 x) 0 + τ*p.1^2*g*(dot p.2 x/hiddenRadius p.2))/π

private theorem feature_radius {m : ℕ} (z : State m) (j : Fin m) :
    CircleMeanDynamics.meanFeature z j=hiddenRadius (ReLUBulk.neuron z j).2/π := by
  unfold CircleMeanDynamics.meanFeature hiddenRadius
  change ‖(CircleEscapeBridge.initial z).w j‖ /π=√((z (j,1))^2+(z (j,2))^2)/π
  rw [Complex.norm_def]
  congr 2
  simp [CircleEscapeBridge.initial,Complex.normSq_apply,pow_two]

/-- Explicit supporting covector for the one-turn ReLU average, proved by
differentiating the exact support identity on an affine line when w≠0. -/
private theorem support_closed {m : ℕ} (z q : State m) (j : Fin m) :
    CircleMeanDynamics.support z j q =
      (dot (ReLUBulk.neuron z j).2 (ReLUBulk.neuron q j).2 /hiddenRadius (ReLUBulk.neuron z j).2)/π := by
  let V := fun t : ℝ => z+t • q
  have v0 : V 0=z := by simp [V]
  have dv (l) : HasDerivAt (fun t => V t l) (q l) 0 := by
    simpa [V] using ((hasDerivAt_id (0:ℝ)).mul_const (q l)).const_add (z l)
  by_cases hw : z (j,1)^2+z (j,2)^2=0
  · have h₁ : z (j,1)=0 := by nlinarith [sq_nonneg (z (j,1)),sq_nonneg (z (j,2))]
    have h₂ : z (j,2)=0 := by nlinarith [sq_nonneg (z (j,1)),sq_nonneg (z (j,2))]
    rw [←CircleMeanDynamics.support_eq]
    simp [CircleMeanDynamics.gate,CircleTangentDrift.actualGate,pre,h₁,h₂,dot,hiddenRadius]
  · have d := (((dv (j,1)).pow 2).add ((dv (j,2)).pow 2)).sqrt (by change V 0 (j,1)^2+V 0 (j,2)^2≠0;rw [v0];exact hw)
    have df : HasDerivAt (fun t => CircleMeanDynamics.meanFeature (V t) j)
      ((dot (ReLUBulk.neuron z j).2 (ReLUBulk.neuron q j).2 /hiddenRadius (ReLUBulk.neuron z j).2)/π) 0 := by
      simp_rw [feature_radius]
      apply (d.div_const π).congr_deriv
      dsimp [hiddenRadius,dot]
      rw [v0];ring
    have ds := CircleMeanDynamics.feature_deriv dv j df.differentiableAt
    rw [v0] at ds
    exact ds.unique df

/-- Angular integration of the *same* physical Gram summand as the grid
equation; valid for arbitrary training gates, including a fractional gate. -/
theorem radial_atom_eq {m : ℕ} (τ : ℝ) (z : State m) (x : Plane) (g : Fin m→ℝ) (j : Fin m) :
    (∫ u, CircleTangentDrift.atom τ z z (CircleTangentDrift.phase u) x
      (fun n => CircleTangentDrift.actualGate (pre z n (CircleTangentDrift.phase u))) g j
       ∂CircleTangentDrift.angularLaw) = radialAtom τ x (g j) (ReLUBulk.neuron z j) := by
  let q : State m := fun k => ![0,x.1,x.2] k.2
  let A := max (pre z j x) 0
  let B := τ*(z (j,0))^2*g j
  have coord (u : ℝ) : pre q j (CircleTangentDrift.phase u)=CircleTangentDrift.dot (CircleTangentDrift.phase u) x := by
    simp [q,pre,CircleTangentDrift.dot]
  have eq (u) : CircleTangentDrift.atom τ z z (CircleTangentDrift.phase u) x
      (fun n => CircleTangentDrift.actualGate (pre z n (CircleTangentDrift.phase u))) g j =
      CircleMeanDynamics.feature z j u*A+B*(CircleMeanDynamics.gate z j u*pre q j (CircleTangentDrift.phase u)) := by
    rw [coord]
    unfold A B CircleTangentDrift.atom CircleMeanDynamics.feature CircleMeanDynamics.gate
    ring
  simp_rw [eq]
  rw [integral_add ((CircleMeanDynamics.feature_integrable z j).mul_const A)
    ((CircleMeanDynamics.gated_integrable z j q).const_mul B),integral_mul_const,integral_const_mul,
    CircleMeanDynamics.meanFeature_eq,feature_radius,CircleMeanDynamics.support_eq,support_closed]
  dsimp [radialAtom,A,B,q,pre,dot]
  ring

/-- Angular row as the explicit sum of actual live neuron atoms. -/
theorem meanEntry_eq {m : ℕ} (hm : 0 < m) (τ : ℝ) (z : State m) (x : Plane) (g : Fin m→ℝ) :
    CircleTangentDrift.meanEntry τ z z x g=
      (∑ j, radialAtom τ x (g j) (ReLUBulk.neuron z j))/m := by
  unfold CircleTangentDrift.meanEntry CircleTangentDrift.angleEntry
  simp_rw [CircleTangentDrift.entry_sum hm]
  rw [integral_div,integral_finsetSum _ (fun j _ => CircleTangentDrift.atom_integrable τ z z x g j)]
  simp_rw [radial_atom_eq]

/-- On each training chamber the apparent grid kink drops out. The radial
chamber formula is smooth wherever the hidden radius is positive. -/
def radialChart (τ : ℝ) (x : Plane) (g : ℝ) (p : Param) :=
  (hiddenRadius p.2*(g*dot p.2 x)+τ*p.1^2*g*(dot p.2 x/hiddenRadius p.2))/π

theorem chart_eq (τ : ℝ) (x : Plane) (g : ℝ) (p : Param) (ad : Admissible (dot p.2 x) g) :
    radialAtom τ x g p=radialChart τ x g p := by
  unfold radialAtom radialChart
  rw [gate_times_input ad]

theorem radialChart_reflect (τ : ℝ) (x : Plane) (g : ℝ) (p : Param) :
    radialChart τ x g (reflect p)=radialChart τ x g p := by simp [radialChart]

theorem radialChart_smooth (τ : ℝ) (x : Plane) (g : ℝ) {p : Param} (hn : 0<hiddenRadius p.2) :
    ContDiffAt ℝ 2 (radialChart τ x g) p := by
  have sq : p.2.1^2+p.2.2^2≠0 := fun h => by simp [hiddenRadius,h] at hn
  have hr : ContDiffAt ℝ 2 (fun q : Param => hiddenRadius q.2) p :=
    (show ContDiffAt ℝ 2 (fun q : Param => q.2.1^2+q.2.2^2) p by fun_prop).sqrt sq
  unfold radialChart dot
  fun_prop (disch := first | assumption | positivity)

/-- Fractional training gates do not produce a jump in the circle row: the
angular normal factor at the face is itself zero. -/
theorem gate_free (τ : ℝ) (x : Plane) (g : ℝ) (p : Param) (ad : Admissible (dot p.2 x) g) :
    radialAtom τ x g p=
      (hiddenRadius p.2*max (dot p.2 x) 0+τ*p.1^2*(max (dot p.2 x) 0/hiddenRadius p.2))/π := by
  unfold radialAtom
  rw [←gate_times_input ad];ring

private abbrev complexOf (w : Plane) : ℂ := ⟨w.1,w.2⟩

private lemma radius_norm (w : Plane) : hiddenRadius w=‖complexOf w‖ := by
  simp [hiddenRadius,Complex.norm_def,Complex.normSq_apply,complexOf,pow_two]

private lemma radius_motion (w v : Plane) :
    |hiddenRadius w-hiddenRadius v| ≤ hiddenRadius (w-v) := by
  simp_rw [radius_norm]
  exact abs_norm_sub_norm_le _ _

private lemma dot_bound (w x : Plane) (hx : CircleTangentDrift.UnitInput x) :
    |dot w x| ≤ hiddenRadius w := by
  apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  unfold dot CircleTangentDrift.UnitInput at *
  nlinarith only [sq_nonneg (x.1*w.2-x.2*w.1),
    mul_nonneg (sub_nonneg.mpr hx) (add_nonneg (sq_nonneg w.1) (sq_nonneg w.2))]

private theorem quotient {r s u v h : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hv : 0 ≤ v) (vs : v ≤ s)
    (h₁ : |s-r| ≤ h) (h₂ : |v-u| ≤ h) :
    |v/s-u/r| ≤ 2*h/r := by
  by_cases he : s=0
  · subst s
    have e : v=0 := le_antisymm vs hv
    subst v
    simp only [zero_div,zero_sub,abs_neg] at h₂ ⊢
    rw [abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg u]) hr.le
  have H : |v/s| ≤ 1 := by rw [abs_of_nonneg (div_nonneg hv hs),div_le_one (lt_of_le_of_ne hs (Ne.symm he))];exact vs
  have eq : v/s-u/r = ((v/s)*(r-s)+(v-u))/r := by field_simp;ring
  rw [eq,abs_div,abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_sub_comm r s]
  have b := mul_le_mul H h₁ (abs_nonneg _) zero_le_one
  linarith

private theorem scalar_motion {a b r s u v ρ τ : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hv : 0 ≤ v) (vs : v ≤ s) (hp : 0 ≤ ρ) (le : ρ ≤ 1)
    (ha : |b-a| ≤ ρ*(|a|+r)) (hb : |s-r| ≤ ρ*(|a|+r)) (hc : |v-u| ≤ ρ*(|a|+r)) :
    |(s*v+τ*b^2*(v/s))-(r*u+τ*a^2*(u/r))| ≤
        3*(1+|τ|)*ρ*((|a|+r)^2+(|a|+r)^3/r) := by
  let S := |a|+r
  have ha₀ : |a| ≤ S := by dsimp [S];linarith
  have hr₀ : r ≤ S := by dsimp [S];linarith [abs_nonneg a]
  have Sn : 0 ≤ S := hr.le.trans hr₀
  have hh : ρ*S ≤ S := mul_le_of_le_one_left Sn le
  have vb : |v| ≤ 2*S := by rw [abs_of_nonneg hv];linarith [le_abs_self (s-r),hb.trans hh]
  have bb : |b| ≤ 2*S := by
    have v := abs_add_le (b-a) a
    rw [sub_add_cancel] at v
    linarith [ha.trans hh]
  have sv : |v/s| ≤ 1 := by
    by_cases he : s=0
    · simp [he]
    · rw [abs_of_nonneg (div_nonneg hv hs),div_le_one (lt_of_le_of_ne hs (Ne.symm he))];exact vs
  have e₁ : |(s-r)*v+r*(v-u)| ≤ 3*ρ*S^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hr]
    exact (add_le_add (mul_le_mul hb vb (abs_nonneg _) (mul_nonneg hp Sn))
      (mul_le_mul hr₀ hc (abs_nonneg _) Sn)).trans_eq (by ring)
  have ba : |b+a| ≤ 3*S := (abs_add_le _ _).trans (by linarith)
  have e₂ : |(b-a)*(b+a)*(v/s)+a^2*(v/s-u/r)| ≤ 3*ρ*S^2+2*ρ*S^3/r := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg (sq_nonneg a)]
    have H := mul_le_mul (mul_le_mul ha ba (abs_nonneg _) (mul_nonneg hp Sn)) sv (abs_nonneg _) (by positivity)
    have U : a^2 ≤ S^2 := by rw [←sq_abs a];exact pow_le_pow_left₀ (abs_nonneg _) ha₀ _
    have V := mul_le_mul U (quotient hr hs hv vs hb hc) (abs_nonneg _) (sq_nonneg _)
    exact (add_le_add H V).trans_eq (by ring)
  rw [show (s*v+τ*b^2*(v/s))-(r*u+τ*a^2*(u/r)) =
      ((s-r)*v+r*(v-u))+τ*((b-a)*(b+a)*(v/s)+a^2*(v/s-u/r)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply (add_le_add e₁ (mul_le_mul_of_nonneg_left e₂ (abs_nonneg _))).trans
  change _ ≤ 3*(1+|τ|)*ρ*(S^2+S^3/r)
  have p₁ : 0 ≤ ρ*S^3/r := by positivity
  have p₂ : 0 ≤ |τ| *(ρ*S^3/r) := mul_nonneg (abs_nonneg _) p₁
  ring_nf at p₁ p₂ ⊢
  linarith only [p₁,p₂]

/-- Uniform angular atom increment, including paths that cross the radial
origin. Its right side is an integrable initial-mark envelope at all times. -/
theorem tube_bound {m : ℕ} {p q : State m} {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : ρ ≤ 1) (τ : ℝ)
    (x : Plane) (hx : CircleTangentDrift.UnitInput x) (j : Fin m)
    (ht : CircleTangentDrift.Tube ρ p q) (g₀ g : ℝ) (h₀ : Admissible (pre p j x) g₀)
    (h : Admissible (pre q j x) g) (hn : 0<hiddenRadius (ReLUBulk.neuron p j).2) :
    |radialAtom τ x g (ReLUBulk.neuron q j)-radialAtom τ x g₀ (ReLUBulk.neuron p j)| ≤
      (3*(1+|τ|)/π)*ρ*radialMajorant (ReLUBulk.neuron p j) := by
  let P := ReLUBulk.neuron p j
  let Q := ReLUBulk.neuron q j
  have radius_le (z : State m) : hiddenRadius (ReLUBulk.neuron z j).2 ≤ CircleTangentDrift.length z j := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (sqrt_nonneg _)).mp
    change (hiddenRadius (ReLUBulk.neuron z j).2)^2 ≤ (CircleTangentDrift.length z j)^2
    rw [CircleTangentDrift.length_sq,hiddenRadius,sq_sqrt (by positivity)]
    dsimp only [ReLUBulk.neuron]
    nlinarith [sq_nonneg (z (j,0))]
  have LS : CircleTangentDrift.length p j ≤ size P := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (abs_nonneg _) (sqrt_nonneg _))).mp
    change (CircleTangentDrift.length p j)^2 ≤ (size P)^2
    rw [CircleTangentDrift.length_sq]
    unfold size
    rw [add_sq,sq_abs,hiddenRadius,sq_sqrt (by positivity)]
    dsimp [P,ReLUBulk.neuron]
    nlinarith [mul_nonneg (abs_nonneg (p (j,0))) (sqrt_nonneg ((p (j,1))^2+(p (j,2))^2))]
  have mov := (ht j).trans (mul_le_mul_of_nonneg_left LS hρ)
  have diff := (radius_motion Q.2 P.2).trans ((radius_le (q-p)).trans mov)
  have dp := (CircleTangentDrift.pre_motion p q x j hx ht).trans (mul_le_mul_of_nonneg_left LS hρ)
  have bd := scalar_motion (τ:=τ) hn (sqrt_nonneg _) (le_max_right (pre q j x) 0)
      (max_le ((le_abs_self _).trans (dot_bound Q.2 x hx)) (sqrt_nonneg _)) hρ hu
      ((CircleTangentDrift.readout_bound (q-p) j).trans mov) diff ((abs_max_sub_max_le_abs _ _ 0).trans dp)
  rw [gate_free τ x g Q h,gate_free τ x g₀ P h₀,←sub_div,abs_div,abs_of_pos pi_pos]
  exact (div_le_div_of_nonneg_right bd pi_pos.le).trans_eq (by unfold radialMajorant size;ring)

end CircleFiniteWidth.ReLURadialAtom
