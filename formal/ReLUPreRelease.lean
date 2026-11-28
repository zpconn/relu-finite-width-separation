module
public import ReLUUniformTracking
public import ReLUEmpiricalEntry
public import ReLUResonance
import all CircleGridSpectrum
import all CircleKernelIdentification
import all CircleTangentDrift
import all SmoothStaticAtom
import all ReLUResonance
import all N3RateData
import all ReLULocalization
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic

/-! The row-difference Duhamel source at the three-node slow release.
The factor sqrt(3) turns the Hilbert-space RMS state back into the physical
difference of the two reflected training residuals. -/
@[expose] public section
noncomputable section
namespace CircleFiniteWidth.ReLUPreRelease
open Real MeasureTheory Set Filter CircleFlowPath CircleTangentDrift CircleGridSpectrum
open CircleKernelIdentification ReLULocalization ReLUMirroredLocalization ReLUExperiment
open N3RateData ReLUResonance MirrorParity SmoothStaticAtom
open scoped Topology

private theorem wrapped (τ : ℝ) : polarNTK τ (4*π/3)=polarNTK τ (2*π/3) := by
  have hper (x : ℝ) : cartesianKernel τ 0 (x+2*π)=cartesianKernel τ 0 x := by
    simp [cartesianKernel,cartesianProduct,projection]
  have h := hper (-(2*π/3))
  rw [show -(2*π/3)+2*π=4*π/3 by ring] at h
  simpa only [cartesian_kernel_isotropic,sub_zero,abs_neg,
    abs_of_nonneg (by positivity : 0≤4*π/3),abs_of_nonneg (by positivity : 0≤2*π/3)] using h

theorem sampled_three (τ : ℝ) (i j : Fin 3) : sampledMatrix τ i j =
    if i=j then polarNTK τ 0 else polarNTK τ (2*π/3) := by
  rw [sampledMatrix_cartesian,cartesian_kernel_isotropic]
  fin_cases i <;> fin_cases j <;> norm_num [physicalAngle]
  all_goals ring_nf
  all_goals try norm_num
  all_goals convert wrapped τ using 1 <;> congr 1 <;> ring

theorem kernel_apply (q : Bool) (v : ReLULocalization.Grid 3) (i : Fin 3) :
    ReLUMirroredLocalization.kernel 3 q v i = gridAction (SmoothBias.rate q) (fun j => v j) i := by
  rw [ReLUMirroredLocalization.kernel,gramOp_apply]
  simp only [gridAction,sampled_three,Nat.cast_ofNat]


def proj : ReLULocalization.Grid 3 →L[ℝ] ℝ :=
  sqrt 3 • (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 3)-EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3))

theorem proj_apply (v : ReLULocalization.Grid 3) : proj v = sqrt 3*(v 1-v 2) := rfl

theorem proj_rms (v : Fin 3 → ℝ) : proj (rmsCoordinates v) = v 1-v 2 := by
  rw [proj_apply];change sqrt 3*(v 1/sqrt (3:ℕ)-v 2/sqrt (3:ℕ))=_
  norm_num only [Nat.cast_ofNat]
  field_simp

theorem proj_kernel (q : Bool) (v : ReLULocalization.Grid 3) :
    proj (ReLUMirroredLocalization.kernel 3 q v) = rate1 (SmoothBias.rate q)*proj v := by
  simp only [proj_apply,kernel_apply,mode_decomposition];ring

def target (i : Fin 3) := 1+(circleGrid 3 i).1
def modeState (τ t : ℝ) : ReLULocalization.Grid 3 := rmsCoordinates (modes (rate0 τ) (rate1 τ) t)

private theorem cosine_sum : (∑ i : Fin 3, (circleGrid 3 i).1)=0 := by
  have h := reflected_modes 0 0 0
  simp only [modes,R,mul_zero,neg_zero,exp_zero,one_mul] at h
  have hz : (circleGrid 3 0).1=1 := by simp [circleGrid,CircleEscape.gridPoint]
  rw [Fin.sum_univ_three,hz];linarith [h.1,h.2]

theorem modeState_start (τ : ℝ) : modeState τ 0 = rmsCoordinates (-target) := by
  unfold modeState
  congr 1; funext i
  simp only [modes,mul_zero,exp_zero,one_mul,target,Pi.neg_apply];ring

theorem modeState_deriv (q : Bool) (t : ℝ) :
    HasDerivAt (modeState (SmoothBias.rate q))
      (-(ReLUMirroredLocalization.kernel 3 q (modeState (SmoothBias.rate q) t))) t := by
  let a := rate0 (SmoothBias.rate q)
  let b := rate1 (SmoothBias.rate q)
  have H (d : ℝ) : HasDerivAt (fun s : ℝ => exp (-d*s)) (-d*exp (-d*t)) t := by
    convert ((hasDerivAt_id t).const_mul (-d)).exp using 1 <;> simp [mul_comm]
  let v (i : Fin 3) := a*exp (-a*t)+b*exp (-b*t)*(circleGrid 3 i).1
  have h (i : Fin 3) : HasDerivAt (fun s => modes a b s i) (v i) t := by
    convert (H a).neg.sub ((H b).mul_const (circleGrid 3 i).1) using 1
    · rfl
    · unfold v;ring
  apply (CircleTangentDrift.rms_deriv h).congr_deriv
  ext i
  rw [PiLp.neg_apply,kernel_apply,mode_decomposition]
  change v i/sqrt (3:ℕ) = -(b*(modes a b t i/sqrt (3:ℕ))+(a-b)*(∑ j, modes a b t j/sqrt (3:ℕ))/3)
  simp only [←Finset.sum_div,modes,Finset.sum_sub_distrib,←Finset.mul_sum,cosine_sum,
    mul_zero,sub_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,v]
  ring

theorem projected_modes (τ t : ℝ) : proj (modeState τ t)=0 := by
  rw [modeState,proj_rms,(reflected_modes _ _ t).1,(reflected_modes _ _ t).2,sub_self]


theorem exact_modes (q : Bool) :
    reference (ReLUMirroredLocalization.kernel 3 q) (rmsCoordinates (-target)) =
      modeState (SmoothBias.rate q) := by
  let K := ReLUMirroredLocalization.kernel 3 q
  apply ODE_solution_unique_univ (s:=fun _ => univ) (t₀:=0) (v:=fun _ v => -(K v))
    (fun _ => (-K).lipschitzWith.lipschitzOnWith)
  · exact fun t => ⟨CircleSmoothStatic.residual_deriv _ _ t,mem_univ _⟩
  · exact fun t => ⟨modeState_deriv _ t,mem_univ _⟩
  · rw [modeState_start]; exact CircleSmoothStatic.residual_zero _ _

/-- Exponential convolution weight for the row-difference eigenmode. -/
def wgt (b T t : ℝ) := exp (-b*(T-t))

private theorem wgt_deriv (b T t : ℝ) : HasDerivAt (wgt b T) (b*wgt b T t) t := by
  unfold wgt
  convert (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (-b)).exp using 1 <;> simp [mul_comm]

/-- Scalar integrating-factor identity on an arbitrary absolutely continuous
curve, before any gate representative is selected. -/
theorem projection_formula (r : ℝ → ReLULocalization.Grid 3) {T b : ℝ} (hT : 0≤T)
    (ac : AbsolutelyContinuousOnInterval r 0 T)
    (diff : ∀ᵐ t : ℝ, t ∈ Icc 0 T → DifferentiableAt ℝ r t) (h0 : proj (r 0)=0) :
    proj (r T) = ∫ t in 0..T, wgt b T t*(proj (deriv r t)+b*proj (r t)) := by
  let p (t : ℝ) := proj (r t)
  have hP : AbsolutelyContinuousOnInterval p 0 T := proj.lipschitzWith.comp_absolutelyContinuousOnInterval ac
  have hW : ContDiff ℝ 1 (wgt b T) := by unfold wgt;fun_prop
  have H := (hW.contDiffOn.absolutelyContinuousOnInterval (a:=0) (b:=T)).fun_mul hP
  have hF := H.integral_deriv_eq_sub
  have eq : (∫ t in 0..T, deriv (fun s => wgt b T s*p s) t) =
      ∫ t in 0..T, wgt b T t*(proj (deriv r t)+b*p t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [diff] with t ht hm
    have hm' : t ∈ Icc 0 T := by simpa [uIcc_of_le hT] using uIoc_subset_uIcc hm
    have hp : HasDerivAt p (proj (deriv r t)) t :=
      proj.hasFDerivAt.comp_hasDerivAt t (ht hm').hasDerivAt
    change deriv (wgt b T * p) t = _
    rw [((wgt_deriv b T t).mul hp).deriv]
    ring
  rw [←eq]
  simpa [wgt,p,h0] using hF.symm

/-- Physical source for the part generated after initialization. Its
definition is canonical even if the gate selections vary on a face. -/
def moving (A₀ : ReLULocalization.Op 3) (r : ℝ → ReLULocalization.Grid 3) (t : ℝ) :=
  proj (deriv r t+A₀ (r t))

theorem moving_on_gates {m : ℕ} {y : Fin 3 → ℝ} {z : ℝ → State m} {τ T : ℝ}
    (F : IsFlow (circleInput 3) y (1/sqrt m) τ T z) :
    let r := fun t => gridR y (z t)
    let A₀ := initialOp (N:=3) τ (z 0)
    ∀ᵐ t : ℝ, t ∈ uIcc 0 T → ∃ g : Fin 3 → Fin m → ℝ, gridGates (z t) g ∧
      moving A₀ r t = -proj ((gramOp (gridGram τ (z t) g)-A₀) (r t)) := by
  intro r A₀
  filter_upwards [grid_ode F] with t ht hm
  obtain ⟨g,ad,dr⟩ := ht hm
  refine ⟨g,ad,?_⟩
  have hd : deriv r t = -(gramOp (gridGram τ (z t) g) (r t)) := dr.deriv
  simp [moving,hd];abel

theorem split_integrand (q : Bool) (A₀ : ReLULocalization.Op 3)
    (r : ℝ → ReLULocalization.Grid 3) (t : ℝ) :
    let K := ReLUMirroredLocalization.kernel 3 q
    let f := modeState (SmoothBias.rate q) t
    proj (deriv r t)+rate1 (SmoothBias.rate q)*proj (r t) =
      moving A₀ r t+proj ((K-A₀) f)+proj ((K-A₀) (r t-f)) := by
  intro K f
  rw [←proj_kernel]
  simp only [moving,map_add,map_sub,sub_apply];abel

/-- Uniform pointwise bound for the quadratic product of the static Gram
deviation and the tracked residual error. -/
theorem product_bound (K A₀ : ReLULocalization.Op 3) (v f : ReLULocalization.Grid 3) :
    |proj ((K-A₀) (v-f))| ≤ ‖proj‖*(‖K-A₀‖*‖v-f‖) :=
  (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((K-A₀).le_opNorm _) (norm_nonneg _))


private theorem init_coordinate {L : ℕ} (hL : 0 < L) (τ : ℝ) (z : Sample L)
    (r : Fin 3 → ℝ) (i : Fin 3) :
    sqrt 3 * ((initialOp (N:=3) τ (initial z)) (rmsCoordinates r) i) =
      (L:ℝ)⁻¹ * ∑ j,atomAction τ (z j) r i := by
  rw [initialOp,gramOp_apply]
  have ent (j : Fin 3) : gridGram τ (initial z) (startGates (initial z)) i j =
      (L:ℝ)⁻¹*∑ k,raw .frozen τ (z k) (circleGrid 3 i) (circleGrid 3 j) :=
    ReLUProjectedDrift.live_entry hL τ _ _ z
  simp_rw [ent]
  change sqrt 3 * ((∑ j,((L:ℝ)⁻¹*∑ k,raw .frozen τ (z k) _ _)*(r j/sqrt (3:ℕ)))/(3:ℕ))=_
  simp only [Nat.cast_ofNat,atomAction,mul_assoc, Finset.sum_mul, ←Finset.mul_sum,
    ←Finset.sum_div,mul_div_assoc]
  rw [Finset.sum_comm]
  field_simp
  ring_nf
  simp_rw [←Finset.sum_mul]
  field_simp

theorem static_source {L : ℕ} (hL : 0 < L) (q : Bool) (z : Sample L) (t : ℝ) :
    let τ := SmoothBias.rate q
    proj ((ReLUMirroredLocalization.kernel 3 q-initialOp (N:=3) τ (initial z)) (modeState τ t)) =
      -((L:ℝ)⁻¹*∑ j, (atomAction τ (z j) (modes (rate0 τ) (rate1 τ) t) 1 -
        atomAction τ (z j) (modes (rate0 τ) (rate1 τ) t) 2)) := by
  intro τ
  rw [sub_apply,map_sub,proj_kernel,projected_modes,mul_zero,zero_sub,proj_apply,mul_sub]
  simp only [modeState, init_coordinate hL τ z, Finset.sum_sub_distrib,mul_sub]

theorem static_integral {L : ℕ} (hL : 0 < L) (q : Bool) (z : Sample L) (ε : ℝ) :
    let τ := SmoothBias.rate q
    let a := rate0 τ
    let b := rate1 τ
    let T := zeroTime a b
    (∫ t in 0..T, wgt b T t*proj ((ReLUMirroredLocalization.kernel 3 q-initialOp (N:=3) τ (initial z))
      (modeState τ t)))/ε = staticProjection a b τ ε z := by
  intro τ a b T
  let action (j : Fin L) (t : ℝ) := atomAction τ (z j) (modes a b t) 1 - atomAction τ (z j) (modes a b t) 2
  have eq (t : ℝ) : wgt b T t*proj ((ReLUMirroredLocalization.kernel 3 q-initialOp (N:=3) τ (initial z))
      (modeState τ t)) = -((L:ℝ)⁻¹)*(∑ j,wgt b T t*action j t) := by
    rw [static_source hL q z t, ←Finset.mul_sum]
    change _ * (-((L:ℝ)⁻¹ * ∑ j,action j t)) = _
    ring
  have ci (j : Fin L) : Continuous (fun t => wgt b T t*action j t) := by
    dsimp [action,atomAction,modes,wgt]; fun_prop
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
    (fun j _ => (ci j).intervalIntegrable _ _)]
  simp only [ReLUResonance.staticProjection,influence,Finset.sum_neg_distrib,action,wgt]
  dsimp [T,a,b]
  ring


private theorem derivative_projected {r : ℝ → ReLULocalization.Grid 3} {T : ℝ}
    (ac : AbsolutelyContinuousOnInterval r 0 T)
    (diff : ∀ᵐ t : ℝ, t ∈ uIcc 0 T → DifferentiableAt ℝ r t) :
    IntervalIntegrable (fun t => proj (deriv r t)) volume 0 T := by
  let p := fun t => proj (r t)
  have h : AbsolutelyContinuousOnInterval p 0 T := proj.lipschitzWith.comp_absolutelyContinuousOnInterval ac
  apply h.intervalIntegrable_deriv.congr_ae
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [diff] with t d hm
  exact (proj.hasFDerivAt.comp_hasDerivAt t (d (uIoc_subset_uIcc hm)).hasDerivAt).deriv

def dynamicTerm {L : ℕ} (z : Sample L) (Z : Trajectories L) (q : Bool) (T : ℝ) :=
  let τ := SmoothBias.rate q
  ∫ t in 0..T, wgt (rate1 τ) T t*moving (initialOp τ (initial z)) (fun s => gridR target (Z q z s)) t

def quadraticTerm {L : ℕ} (z : Sample L) (Z : Trajectories L) (q : Bool) (T : ℝ) :=
  let τ := SmoothBias.rate q
  ∫ t in 0..T, wgt (rate1 τ) T t*proj ((ReLUMirroredLocalization.kernel 3 q-initialOp (N:=3) τ (initial z))
    (gridR target (Z q z t)-modeState τ t))

/-- Exact three-term Duhamel identity for the physical, coupled residual.
Only the positive release time of the slow learning rate is used here. -/
theorem physical_decomposition {L : ℕ} (hL : 0 < L) (Z : Trajectories L) (P : Physical target Z)
    (z : Sample L) (ε : ℝ) :
    let τ := SmoothBias.rate false
    let a := rate0 τ
    let b := rate1 τ
    let T := zeroTime a b
    proj (gridR target (Z false z T))/ε = staticProjection a b τ ε z+
      dynamicTerm z Z false T/ε+quadraticTerm z Z false T/ε := by
  intro τ a b T
  have hT : 0≤T := (time_pos rate_orders.1).le
  let r := fun t => gridR target (Z false z t)
  let K := ReLUMirroredLocalization.kernel 3 false
  let A := initialOp (N:=3) τ (initial z)
  let f := modeState τ
  let D := fun t => moving A r t
  let S := fun t => proj ((K-A) (f t))
  let E := fun t => proj ((K-A) (r t-f t))
  have fd : Differentiable ℝ f := fun t => (modeState_deriv false t).differentiableAt
  have fC := fd.continuous
  have F := P.flow false z T hT
  have ac : AbsolutelyContinuousOnInterval r 0 T := grid_ac F
  have diff : ∀ᵐ t : ℝ, t ∈ uIcc 0 T → DifferentiableAt ℝ r t := by
    filter_upwards [grid_ode F] with t d hm
    obtain ⟨_,_,dr⟩ := d hm; exact dr.differentiableAt
  have ini : proj (r 0)=0 := by
    change proj (gridR target (Z false z 0))=0
    rw [P.initial,mirror_gridR,←modeState_start τ,projected_modes]
  have id := projection_formula r hT ac (by simpa only [uIcc_of_le hT] using diff) ini (b:=b)
  have wc : Continuous (wgt b T) := by unfold wgt;fun_prop
  have sc : Continuous S := proj.continuous.comp ((K-A).continuous.comp fC)
  have ec : ContinuousOn E (uIcc 0 T) :=
    proj.continuous.comp_continuousOn ((K-A).continuous.comp_continuousOn
      (ac.continuousOn.sub fC.continuousOn))
  have dI : IntervalIntegrable D volume 0 T := by
    have h := (derivative_projected ac diff).add
      (proj.continuous.comp_continuousOn (A.continuous.comp_continuousOn ac.continuousOn)).intervalIntegrable
    simpa only [D,moving,map_add,Function.comp_apply] using h
  have wD := dI.continuousOn_mul wc.continuousOn
  have wS : IntervalIntegrable (fun t => wgt b T t * S t) volume 0 T := (wc.mul sc).intervalIntegrable _ _
  have wE : IntervalIntegrable (fun t => wgt b T t*E t) volume 0 T := (wc.continuousOn.mul ec).intervalIntegrable
  have split (t : ℝ) : wgt b T t*(proj (deriv r t)+b*proj (r t)) =
      (wgt b T t*D t+wgt b T t*S t)+wgt b T t*E t := by
    rw [split_integrand false A r t];dsimp only [D,S,E,f,K,b,τ];ring
  simp_rw [split] at id
  rw [intervalIntegral.integral_add (wD.add wS) wE,intervalIntegral.integral_add wD wS] at id
  change proj (r T)/ε=_
  rw [id]
  have sterm := static_integral hL false z ε
  change (∫ t in 0..T,wgt b T t*S t)/ε=staticProjection a b τ ε z at sterm
  rw [←sterm]
  change (_+_+_)/ε = _+(∫ t in 0..T,wgt b T t*D t)/ε+(∫ t in 0..T,wgt b T t*E t)/ε
  ring

end CircleFiniteWidth.ReLUPreRelease
