module
public import FrozenPopulation
public import SmoothStaticAtom
public import SmoothStaticTaylor
import all MirrorParity
import all SmoothStaticAtom
import all SmoothStaticTaylor
import all SmoothCoercivity
import all CircleEscape
import all CircleTangentDrift
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic

/-! Rotational invariance on the actual Gaussian law makes the averaged population row
and every column sum of the population training Gram constant. The static response at
all finite times and at the interpolating endpoint therefore depends only on grid mean. -/
public section
noncomputable section
open scoped NNReal
open MeasureTheory ProbabilityTheory Real MirrorParity CircleTangentDrift
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.SmoothStaticAtom
namespace CircleFiniteWidth.SmoothPopulationSlope

abbrev normal := gaussianReal 0 1

private theorem complex_coordinates : MeasurePreserving Complex.measurableEquivRealProd
    (stdGaussian ℂ) (normal.prod normal) := by
  refine ⟨Complex.measurableEquivRealProd.measurable, ?_⟩
  rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI,
    Measure.map_map Complex.measurableEquivRealProd.measurable (by fun_prop)]
  have he : Complex.measurableEquivRealProd ∘
      (fun x : Fin 2 → ℝ => ∑ i, x i • Complex.orthonormalBasisOneI i) =
      MeasurableEquiv.finTwoArrow := by
    funext x
    simp [Complex.measurableEquivRealProd_apply,Complex.coe_orthonormalBasisOneI,
      Fin.sum_univ_two,Complex.real_smul,MeasurableEquiv.finTwoArrow]
  rw [he]
  exact (measurePreserving_finTwoArrow normal).map_eq

@[expose] def rotate (s : ℝ) : Plane ≃ᵐ Plane :=
  Complex.measurableEquivRealProd.symm.trans
    ((rotation (Circle.exp s)).toHomeomorph.toMeasurableEquiv.trans
      Complex.measurableEquivRealProd)

theorem rotate_law (s : ℝ) : MeasurePreserving (rotate s)
    (normal.prod normal) (normal.prod normal) := by
  have h : MeasurePreserving (rotation (Circle.exp s)) (stdGaussian ℂ) (stdGaussian ℂ) :=
    ⟨(rotation _).continuous.measurable, stdGaussian_map _⟩
  exact complex_coordinates.comp (h.comp complex_coordinates.symm)

@[expose] def rotateSeed (s : ℝ) : Param ≃ᵐ Param :=
  (MeasurableEquiv.refl ℝ).prodCongr (rotate s)

theorem rotateSeed_law (s : ℝ) : MeasurePreserving (rotateSeed s) gaussianParam gaussianParam :=
  (MeasurePreserving.id normal).prod (rotate_law s)

theorem rotate_coords (s : ℝ) (x : Plane) :
    rotate s x = (cos s*x.1-sin s*x.2,sin s*x.1+cos s*x.2) := by
  change (((Circle.exp s : ℂ)*Complex.mk x.1 x.2).re,
    ((Circle.exp s : ℂ)*Complex.mk x.1 x.2).im) = _
  simp [Circle.coe_exp,Complex.exp_mul_I,Complex.mul_re,Complex.mul_im,←Complex.ofReal_cos,←Complex.ofReal_sin,add_comm]

private theorem rotate_angle (s t : ℝ) : rotate s (anglePoint t) = anglePoint (t+s) := by
  rw [rotate_coords]
  simp [anglePoint,cos_add,sin_add]; constructor <;> ring

private theorem rotate_dot (s : ℝ) (x y : Plane) :
    MirrorParity.dot (rotate s x) (rotate s y) = MirrorParity.dot x y := by
  simp only [rotate_coords,MirrorParity.dot]
  linear_combination (y.1*x.1+y.2*x.2)*(sin_sq_add_cos_sq s)

private theorem raw_rotate (M : Model) (τ s : ℝ) (p : Param) (x y : Plane) :
    raw M τ (rotateSeed s p) (rotate s x) (rotate s y) = raw M τ p x y := by
  have ha : (rotateSeed s p).1=p.1 := rfl
  have hw : (rotateSeed s p).2=rotate s p.2 := rfl
  cases M with
  | smooth σ hs => simp [raw,Model.site,kernel,val,MirrorParity.slope,smoothSite,ha,hw,rotate_dot]
  | frozen =>
    simp only [raw,Model.site,kernel,globalFrozen,frozen_slope,ha,hw,rotate_dot]
    simp [val,frozenSite,rotate_dot]

private def theta {N : ℕ} (j : Fin N) : ℝ := (2*π/N)*(j.val:ℝ)

private theorem grid_eq_angle {N : ℕ} (i : Fin N) : circleGrid N i = anglePoint (theta i) := rfl

private theorem angle_period (t : ℝ) : anglePoint (t+2*π) = anglePoint t := by simp [anglePoint]

private theorem grid_add {N : ℕ} [NeZero N] (i j : Fin N) :
    circleGrid N (i+j) = rotate (theta j) (circleGrid N i) := by
  rw [grid_eq_angle,grid_eq_angle,rotate_angle]
  unfold theta
  rw [Fin.val_add_eq_ite]
  split_ifs with h
  · rw [Nat.cast_sub (by omega),Nat.cast_add]
    have e : 2*π/(N:ℝ)*((i.val:ℝ)+j.val-N)+2*π =
        2*π/N*(i.val:ℝ)+2*π/N*(j.val:ℝ) := by field_simp [NeZero.ne (N:ℝ)]; ring
    rw [←e,angle_period]
  · rw [Nat.cast_add,mul_add]

private theorem row_rotate (M : Model) (τ s : ℝ) (p : Param) (x : Plane) :
    (∫ a, raw M τ (rotateSeed s p) (anglePoint a) (rotate s x) ∂angles) =
      ∫ a, raw M τ p (anglePoint a) x ∂angles := by
  let f := fun a => raw M τ p (anglePoint a) x
  have hf : Function.Periodic f (2*π) := fun t => by simp [f,angle_period]
  have eq (a : ℝ) : raw M τ (rotateSeed s p) (anglePoint a) (rotate s x) = f (a-s) := by
    rw [←show rotate s (anglePoint (a-s)) = anglePoint a by rw [rotate_angle,sub_add_cancel],raw_rotate]
  simp_rw [eq]
  change (∫ a in Set.Icc (0:ℝ) (2*π), f (a-s)) = ∫ a in Set.Icc (0:ℝ) (2*π), f a
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by positivity),←intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_comp_sub_right]
  simpa only [zero_sub,zero_add,sub_eq_neg_add,add_zero] using hf.intervalIntegral_add_eq (-s) 0

/-- Raw matrix and averaged query entries before the RMS-coordinate normalization. -/
@[expose] def populationEntries (N : ℕ) (M : Model) (τ : ℝ) : Entries N :=
  ∫ p, entries N M τ p ∂gaussianParam

/-- Every simultaneous cyclic index shift preserves the actual Gaussian matrix, and
every index shift preserves the query row obtained by integrating around the circle. -/
theorem population_circulant {N : ℕ} [NeZero N] {M : Model} {D : ℝ≥0} (hD : M.growth D)
    (τ : ℝ) (i j d : Fin N) :
    (populationEntries N M τ).1 (i+d) (j+d) = (populationEntries N M τ).1 i j ∧
    (populationEntries N M τ).2 (i+d) = (populationEntries N M τ).2 i := by
  have hi : Integrable (entries N M τ) gaussianParam :=
    ((MirroredMoments.weight_integrable_pow 2).const_mul (envelope D τ)).mono'
      (measurable_entries N M τ).aestronglyMeasurable (ae_of_all _ fun p => entries_bound hD τ p)
  have mat (u v : Fin N) : (populationEntries N M τ).1 u v =
      ∫ p, raw M τ p (circleGrid N u) (circleGrid N v) ∂gaussianParam := by
    let r : (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.proj u
    let e : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj v
    exact ((e.comp (r.comp (ContinuousLinearMap.fst ℝ _ _))).integral_comp_comm hi).symm
  have row (u : Fin N) : (populationEntries N M τ).2 u =
      ∫ p, (1/(2*π)) * ∫ a, raw M τ p (anglePoint a) (circleGrid N u) ∂angles ∂gaussianParam := by
    let e : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj u
    exact ((e.comp (ContinuousLinearMap.snd ℝ _ _)).integral_comp_comm hi).symm
  constructor
  · rw [mat,mat,grid_add i d,grid_add j d]
    rw [←(rotateSeed_law (theta d)).integral_comp' (fun p => raw M τ p _ _)]
    simp only [raw_rotate]
  · rw [row,row,grid_add i d]
    rw [←(rotateSeed_law (theta d)).integral_comp' (fun p => (1/(2*π)) *
      ∫ a, raw M τ p (anglePoint a) (rotate (theta d) (circleGrid N i)) ∂angles)]
    simp only [row_rotate]

/-- Physical grid mean on RMS coordinates: the input vector stores yᵢ/√N. -/
@[expose] def meanRow (N : ℕ) : Grid N →L[ℝ] ℝ := rowOp (fun _ => 1)

/-- The population eigenvalue of the constant mode, in training-time normalization. -/
@[expose] def constantRate (N : ℕ) [NeZero N] (M : Model) (τ : ℝ) : ℝ :=
  (∑ i, (populationEntries N M τ).1 i 0) / (N:ℝ)

/-- The angularly integrated tangent row at the zero-angle training node. -/
@[expose] def constantRow (N : ℕ) [NeZero N] (M : Model) (τ : ℝ) : ℝ :=
  (populationEntries N M τ).2 0

theorem population_mean_mode {N : ℕ} [NeZero N] {M : Model} {D : ℝ≥0} (hD : M.growth D)
    (τ : ℝ) (v : Grid N) :
    meanRow N ((populationAtom N M τ).1 v) = constantRate N M τ * meanRow N v ∧
    (populationAtom N M τ).2 v = constantRow N M τ * meanRow N v := by
  let I := populationEntries N M τ
  have cols (j : Fin N) : (∑ i, I.1 i j) = ∑ i, I.1 i 0 := by
    calc
      _ = ∑ i : Fin N, I.1 (i+j) j := (Equiv.sum_comp (Equiv.addRight j) (fun i => I.1 i j)).symm
      _ = _ := Finset.sum_congr rfl fun i _ => by
        simpa only [zero_add] using (population_circulant hD τ i 0 j).1
  have rows (j : Fin N) : I.2 j = I.2 0 := by
    simpa only [zero_add] using (population_circulant hD τ 0 0 j).2
  rw [population_assembly hD]
  constructor
  · change rowOp (fun _ => 1) (gramOp I.1 v) = (∑ i, I.1 i 0)/(N:ℝ)*rowOp (fun _ => 1) v
    have he (i : Fin N) : ((gramOp I.1) v).ofLp i = (∑ j, I.1 i j * v j)/N := gramOp_apply I.1 v i
    simp only [rowOp_apply,one_mul,he,← Finset.sum_div]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,cols]
    rw [←Finset.mul_sum]
    ring
  · change rowOp I.2 v = I.2 0 * rowOp (fun _ => 1) v
    simp only [rowOp_apply,one_mul,rows,←Finset.mul_sum,mul_div_assoc]

theorem mean_normalized {N : ℕ} (y : Fin N → ℝ) :
    meanRow N (rmsCoordinates y) = (∑ i, y i)/(N:ℝ) := by
  rw [meanRow,rowOp_apply]
  simp only [rmsCoordinates,WithLp.ofLp_toLp,one_mul,←Finset.sum_div,div_div,
    Real.mul_self_sqrt (Nat.cast_nonneg N)]

private theorem mean_residual {N : ℕ} {A : CircleSmoothStatic.Op (Grid N)} {a : ℝ}
    (hA : ∀ v, meanRow N (A v) = a * meanRow N v) (y : Grid N) (t : ℝ) :
    meanRow N (CircleSmoothStatic.residual A y t) = exp (-(a*t)) * meanRow N y := by
  let r := CircleSmoothStatic.residual A y
  let u := fun t => meanRow N (r t)
  have du (s : ℝ) : HasDerivAt u (-(a*u s)) s := by
    simpa only [u,r,Function.comp_def,map_neg,hA] using!
      ((meanRow N).hasFDerivAt.comp_hasDerivAt s (CircleSmoothStatic.residual_deriv A y s))
  have const (s : ℝ) : HasDerivAt (fun t => exp (a*t)*u t) 0 s := by
    have h := (((hasDerivAt_id s).const_mul a).exp.mul (du s))
    convert h using 1 <;> first | rfl | dsimp; ring
  have h := is_const_of_deriv_eq_zero (fun s => (const s).differentiableAt) (fun s => (const s).deriv) t 0
  change exp (a*t)*u t = exp (a*0)*u 0 at h
  simp only [mul_zero,Real.exp_zero,one_mul,u,r,CircleSmoothStatic.residual_zero] at h
  rw [Real.exp_neg,inv_mul_eq_div,eq_div_iff (Real.exp_ne_zero _),mul_comm]
  exact h

/-- The deterministic population coefficient at observation time `some T`, or its
interpolating endpoint `none` when the training Gram is invertible. -/
@[expose] def populationSlope (N : ℕ) [NeZero N] (M : Model) (τ : ℝ) (t : Option ℝ) : ℝ :=
  match t with
  | none => constantRow N M τ / constantRate N M τ
  | some T => constantRow N M τ * ∫ s in (0:ℝ)..T, exp (-(constantRate N M τ * s))

/-- Exact all-time physical readout for arbitrary grid targets, with the same Gram and
circle row of the Gaussian model that enter the finite-network comparison. -/
theorem observable_eq_mean {N : ℕ} [NeZero N] {M : Model} {D : ℝ≥0} (hD : M.growth D)
    (τ : ℝ) (y : Fin N → ℝ) (t : Option ℝ)
    (hinv : t = none → (populationAtom N M τ).1.IsInvertible) :
    CircleSmoothStatic.observable (rmsCoordinates y) t (populationAtom N M τ) =
      populationSlope N M τ t * ((∑ i, y i)/(N:ℝ)) := by
  let A := (populationAtom N M τ).1
  let q := (populationAtom N M τ).2
  let a := constantRate N M τ
  let b := constantRow N M τ
  have gram (v : Grid N) : meanRow N (A v) = a*meanRow N v := (population_mean_mode hD τ v).1
  have row (v : Grid N) : q v = b*meanRow N v := (population_mean_mode hD τ v).2
  rw [←mean_normalized]
  cases t with
  | some T =>
    change (∫ s in (0:ℝ)..T, q (CircleSmoothStatic.residual A (rmsCoordinates y) s)) =
      (b * ∫ s in (0:ℝ)..T, exp (-(a*s))) * meanRow N (rmsCoordinates y)
    simp_rw [row,mean_residual gram]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,mul_assoc]
  | none =>
    have hA := hinv rfl
    have inv (v : Grid N) : A (A.inverse v) = v := (hA.inverse_apply_eq.mp rfl).symm
    have ha : a ≠ 0 := by
      intro hz
      have h := gram (A.inverse (rmsCoordinates (fun _ => 1)))
      rw [inv,mean_normalized,hz,zero_mul] at h
      simp [NeZero.ne (N:ℝ)] at h
    change q (A.inverse (rmsCoordinates y)) = b/a * meanRow N (rmsCoordinates y)
    have h := gram (A.inverse (rmsCoordinates y))
    rw [inv] at h
    rw [row,h]
    field_simp

/-- In particular all physical grid targets of mean one share the same finite-time
and terminal population slope at either layer rate. -/
theorem mean_one_slope {N : ℕ} [NeZero N] {M : Model} {D : ℝ≥0} (hD : M.growth D)
    (rate : Bool → ℝ) (y : Fin N → ℝ) (hy : (∑ i, y i)/(N:ℝ)=1)
    (gap : ∀ d, ∃ k > 0, CircleSmoothStatic.Coercive k (populationAtom N M (rate d)).1)
    (d : Bool) (t : Option ℝ) :
    CircleSmoothStatic.observable (rmsCoordinates y) t (populationAtom N M (rate d)) =
      populationSlope N M (rate d) t := by
  obtain ⟨k,hk,hA⟩ := gap d
  rw [observable_eq_mean hD _ _ _ (fun _ => hA.invertible hk),hy,mul_one]

/-- For a frozen ReLU on any odd grid of size at least three, the endpoint's
invertibility follows from the positive sampled ReLU spectrum at each positive rate. -/
theorem frozen_mean_one_slope {N : ℕ} [NeZero N] (hN : 3 ≤ N) (hodd : Odd N)
    (rate : Bool → ℝ) (hτ : ∀ d, 0 < rate d) (y : Fin N → ℝ) (hy : (∑ i, y i)/(N:ℝ)=1)
    (d : Bool) (t : Option ℝ) :
    CircleSmoothStatic.observable (rmsCoordinates y) t (populationAtom N .frozen (rate d)) =
      populationSlope N .frozen (rate d) t := by
  apply mean_one_slope frozen_growth rate y hy _ d t
  intro q
  refine ⟨rate q/(π*N)^2, by have := hτ q; positivity, ?_⟩
  rw [population_gram frozen_growth rate q,frozen_gridEntry]
  exact (coercive_gridOp_iff _ _).mp (FrozenPopulation.frozen_gap hN hodd rate q (hτ q).le)

/-- Coercivity lower-bounds the decay rate that actually controls the averaged readout. -/
theorem constantRate_ge {N : ℕ} [NeZero N] {M : Model} {D : ℝ≥0} (hD : M.growth D)
    (τ : ℝ) {k : ℝ} (gap : CircleSmoothStatic.Coercive k (populationAtom N M τ).1) :
    k ≤ constantRate N M τ := by
  let v := rmsCoordinates (fun _ : Fin N => (1:ℝ))
  have hv : ‖v‖^2=1 := by simp [v,rmsCoordinates_norm_sq,NeZero.ne (N:ℝ)]
  have hm : meanRow N v=1 := by simp [v,mean_normalized,NeZero.ne (N:ℝ)]
  have h := gap v
  change k*‖v‖^2 ≤ meanRow N ((populationAtom N M τ).1 v) at h
  rw [hv,(population_mean_mode hD τ v).1,hm,mul_one,mul_one] at h
  exact h

/-- Closed form of the finite observation slope, including zero and finite
(non-asymptotic) training times. -/
theorem finite_slope_formula {N : ℕ} [NeZero N] (M : Model) (τ T : ℝ)
    (ha : constantRate N M τ ≠ 0) :
    populationSlope N M τ (some T) = populationSlope N M τ none *
      (1-exp (-(constantRate N M τ*T))) := by
  let a := constantRate N M τ
  change constantRow N M τ * (∫ t in (0:ℝ)..T, exp (-(a*t))) =
    constantRow N M τ / a * (1-exp (-(a*T)))
  simp_rw [show ∀ t : ℝ, -(a*t) = t*(-a) by intro t; ring]
  rw [intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr ha),integral_exp]
  simp
  ring

open Filter in
open scoped Topology in
theorem slope_tendsto {N : ℕ} [NeZero N] {M : Model} {D : ℝ≥0} (hD : M.growth D)
    (τ : ℝ) {k : ℝ} (hk : 0<k) (gap : CircleSmoothStatic.Coercive k (populationAtom N M τ).1) :
    Tendsto (fun T => populationSlope N M τ (some T)) atTop (𝓝 (populationSlope N M τ none)) := by
  have hp := hk.trans_le (constantRate_ge hD τ gap)
  simp_rw [finite_slope_formula M τ _ hp.ne']
  have h : Tendsto (fun t : ℝ => exp (-(constantRate N M τ*t))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hp))
  simpa using (tendsto_const_nhds (x:=populationSlope N M τ none)).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub h)

end CircleFiniteWidth.SmoothPopulationSlope
