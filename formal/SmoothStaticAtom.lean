module

public import MirroredMoments
public import SmoothKernelMotion
public import CircleTangentDrift
import all SmoothCoercivity
import all CircleEscape
import all MirrorParity
import all CircleTangentDrift
import Mathlib.Tactic

/-! Full untruncated Gaussian matrix and circle-row atom for the empirical
static predictor. Training and population queries share the initial neuron. -/
public section
noncomputable section
open scoped NNReal
open MeasureTheory Set MirrorParity CircleTangentDrift
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.MirroredMoments
namespace CircleFiniteWidth.SmoothStaticAtom

/-- In the frozen model the initial mask is evaluated anew at every query
direction. Once the query and seed are fixed it stays fixed during training. -/
inductive Model
  | smooth (σ : ℝ → ℝ) (hσ : ContDiff ℝ 3 σ)
  | frozen

@[expose] def Model.site : Model → Param → Plane → Site
  | .smooth σ hσ, _, x => smoothSite σ hσ x
  | .frozen, p, x => globalFrozen p.2 x

@[expose] def raw (M : Model) (τ : ℝ) (p : Param) (x y : Plane) :=
  kernel τ (M.site p x) (M.site p y) p

abbrev Grid (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev Entries (N : ℕ) := (Fin N → Fin N → ℝ) × (Fin N → ℝ)
abbrev Operators (N : ℕ) := (Grid N →L[ℝ] Grid N) × (Grid N →L[ℝ] ℝ)

@[expose] def assemble (N : ℕ) : Entries N →L[ℝ] Operators N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun e => (gramOp e.1,rowOp e.2)
    map_add' := by
      rintro ⟨K,q⟩ ⟨J,p⟩
      apply Prod.ext
      · ext v i
        change gramOp (K+J) v i = gramOp K v i + gramOp J v i
        rw [gramOp_apply (K+J) v i,gramOp_apply K v i,gramOp_apply J v i]
        simp [add_mul,Finset.sum_add_distrib,add_div]
      · ext v
        simp [rowOp_apply,add_mul, Finset.sum_add_distrib,add_div]
    map_smul' := by
      rintro a ⟨K,q⟩
      apply Prod.ext
      · ext v i
        change gramOp (a • K) v i = a * gramOp K v i
        rw [gramOp_apply (a • K) v i,gramOp_apply K v i]
        simp [mul_assoc,← Finset.mul_sum,mul_div_assoc]
      · ext v
        simp [rowOp_apply, mul_assoc,← Finset.mul_sum,mul_div_assoc] }

@[expose] def entries (N : ℕ) (M : Model) (τ : ℝ) (p : Param) : Entries N :=
  (fun i j => raw M τ p (circleGrid N i) (circleGrid N j),
    fun i => (1/(2*Real.pi)) * ∫ a, raw M τ p (anglePoint a) (circleGrid N i) ∂angles)

@[expose] def atom (N : ℕ) (M : Model) (τ : ℝ) (p : Param) : Operators N :=
  assemble N (entries N M τ p)

theorem raw_measurable {Ω : Type*} [MeasurableSpace Ω] (M : Model) (τ : ℝ)
    {p : Ω → Param} {x y : Ω → Plane} (hp : Measurable p) (hx : Measurable x)
    (hy : Measurable y) : Measurable (fun s => raw M τ (p s) (x s) (y s)) := by
  cases M with
  | smooth σ hσ =>
    have hσ' := hσ.continuous
    have hd := ((show ContDiff ℝ 2 (deriv σ) from hσ.deriv').continuous)
    unfold raw Model.site kernel smoothSite val MirrorParity.slope MirrorParity.dot
    dsimp only
    fun_prop
  | frozen =>
    have mg (z : Ω → Plane) (hz : Measurable z) :
        Measurable (fun s => if 0 < (z s).1*(p s).2.1 + (z s).2*(p s).2.2 then (1:ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const
    have gx := mg x hx
    have gy := mg y hy
    simp only [raw,Model.site,globalFrozen,kernel,frozen_slope]
    unfold val frozenSite MirrorParity.dot
    dsimp only
    fun_prop (disch := measurability)

theorem measurable_entries (N : ℕ) (M : Model) (τ : ℝ) : Measurable (entries N M τ) := by
  let _ : IsFiniteMeasure angles := by unfold angles; infer_instance
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      raw_measurable M τ measurable_id measurable_const measurable_const
  · apply Measurable.of_eval
    intro i
    apply Measurable.const_mul
    have hθ : Measurable anglePoint := by unfold anglePoint; fun_prop
    have h := raw_measurable M τ (Ω := Param × ℝ) measurable_fst
      (hθ.comp measurable_snd) (measurable_const (a := circleGrid N i))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := angles)).measurable

theorem measurable_atom (N : ℕ) (M : Model) (τ : ℝ) : Measurable (atom N M τ) :=
  (assemble N).continuous.measurable.comp (measurable_entries N M τ)

/-- A common bound for the intercept and first derivative at every smooth or
fixed-mask site on the unit circle. -/
def Model.growth (M : Model) (D : ℝ≥0) : Prop :=
  ∀ p x, ‖x‖ ≤ 1 → |(M.site p x).act 0| ≤ D ∧ ∀ z, ‖deriv (M.site p x).act z‖₊ ≤ D

theorem smooth_growth (σ : ℝ → ℝ) (hσ : ContDiff ℝ 3 σ) (D : ℝ≥0) (h0 : |σ 0| ≤ D)
    (h1 : ∀ z, ‖deriv σ z‖₊ ≤ D) : (Model.smooth σ hσ).growth D := fun _ _ _ => ⟨h0,h1⟩

theorem frozen_growth : Model.frozen.growth 1 := by
  intro p x _
  unfold Model.site globalFrozen
  set g : ℝ := if 0 < MirrorParity.dot p.2 x then 1 else 0
  have hg : |g| ≤ 1 := by dsimp [g]; split <;> norm_num
  constructor
  · simp [frozenSite]
  · intro z
    change ‖deriv (fun a : ℝ => g*a) z‖ ≤ (1:ℝ)
    simpa using hg

theorem angle_unit (a : ℝ) : ‖anglePoint a‖ ≤ 1 :=
  max_le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)

theorem grid_unit' (N : ℕ) (i : Fin N) : ‖circleGrid N i‖ ≤ 1 :=
  angle_unit _

theorem dot_bound (x y : Plane) : |MirrorParity.dot x y| ≤ 2*‖x‖*‖y‖ := by
  have h (a b : ℝ) (ha : ‖a‖ ≤ ‖x‖) (hb : ‖b‖ ≤ ‖y‖) :
      |a*b| ≤ ‖x‖*‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
  unfold MirrorParity.dot
  rw [mul_comm y.1 x.1,mul_comm y.2 x.2]
  apply (abs_add_le ..).trans
  linarith only [h x.1 y.1 (norm_fst_le x) (norm_fst_le y),h x.2 y.2 (norm_snd_le x) (norm_snd_le y)]

private theorem val_bound {M : Model} {D : ℝ≥0} (hD : M.growth D) (p : Param)
    (x : Plane) (hx : ‖x‖ ≤ 1) :
    |val (M.site p x) p.2| ≤ (2*D)*weight p := by
  obtain ⟨h0,h1⟩ := hD p x hx
  have lip := lipschitzWith_of_nnnorm_deriv_le ((M.site p x).smooth.differentiable (by decide)) h1
  have spec : (M.site p x).x = x := by cases M <;> rfl
  have dot' : |MirrorParity.dot p.2 x| ≤ 2*‖p‖ := by
    apply (dot_bound _ _).trans
    calc
      2*‖p.2‖*‖x‖ ≤ 2*‖p‖*1 := by gcongr; exact norm_snd_le p
      _ = _ := mul_one _
  have hf := lip.dist_le_mul (MirrorParity.dot p.2 x) 0
  rw [Real.dist_eq, Real.dist_eq,sub_zero] at hf
  have hz := abs_sub_abs_le_abs_sub ((M.site p x).act (MirrorParity.dot p.2 x)) ((M.site p x).act 0)
  unfold val
  rw [spec]
  dsimp [weight]
  nlinarith only [hf,hz,h0,mul_le_mul_of_nonneg_left dot' D.coe_nonneg,D.coe_nonneg]

def envelope (D : ℝ≥0) (τ : ℝ) := (2*(D:ℝ))^2 + 2*|τ| *(D:ℝ)^2

theorem raw_bound {M : Model} {D : ℝ≥0} (hD : M.growth D) (τ : ℝ)
    (p : Param) (x y : Plane) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |raw M τ p x y| ≤ envelope D τ*(weight p)^2 := by
  have xs : (M.site p x).x = x := by cases M <;> rfl
  have ys : (M.site p y).x = y := by cases M <;> rfl
  have u := val_bound hD p x hx
  have v := val_bound hD p y hy
  have w := (zero_le_one.trans (weight_one_le p))
  have hx' : |MirrorParity.slope (M.site p x) p.2| ≤ D := (hD p x hx).2 _
  have hy' : |MirrorParity.slope (M.site p y) p.2| ≤ D := (hD p y hy).2 _
  have ha : |p.1| ≤ weight p := by
    change ‖p.1‖ ≤ 1+‖p‖
    linarith only [norm_fst_le p]
  have hd : |MirrorParity.dot x y| ≤ 2 := by
    apply (dot_bound _ _).trans
    calc 2*‖x‖*‖y‖ ≤ 2*(1:ℝ)*1 := by gcongr
         _ = _ := by norm_num
  unfold raw kernel
  rw [xs,ys]
  apply (abs_add_le ..).trans
  simp only [abs_mul,abs_pow]
  calc
    _ ≤ ((2*D)*weight p)*((2*D)*weight p)+
      |τ| *(weight p)^2*(D:ℝ)*(D:ℝ)*2 := by gcongr
    _ = _ := by unfold envelope; ring

theorem entries_bound {N : ℕ} {M : Model} {D : ℝ≥0} (hD : M.growth D) (τ : ℝ)
    (p : Param) : ‖entries N M τ p‖ ≤ envelope D τ*(weight p)^2 := by
  let E := envelope D τ*(weight p)^2
  have hE : 0 ≤ E := by dsimp [E,envelope]; positivity
  change max ‖(entries N M τ p).1‖ ‖(entries N M τ p).2‖ ≤ E
  apply max_le ((pi_norm_le_iff_of_nonneg hE).2 (fun i =>
    (pi_norm_le_iff_of_nonneg hE).2 (fun j => raw_bound hD τ p _ _ (grid_unit' N i) (grid_unit' N j))))
  apply (pi_norm_le_iff_of_nonneg hE).2
  intro i
  let _ : IsFiniteMeasure angles := by unfold angles; infer_instance
  have hmass : angles.real univ = 2*Real.pi := by
    simp [Measure.real,angles,Real.volume_Icc,Real.pi_pos.le]
  have h := norm_integral_le_of_norm_le (μ := angles)
    (f := fun a => raw M τ p (anglePoint a) (circleGrid N i)) (integrable_const E)
    (ae_of_all _ fun a => raw_bound hD τ p _ _ (angle_unit a) (grid_unit' N i))
  change |(1/(2*Real.pi)) * _| ≤ E
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(2*Real.pi))]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(2*Real.pi))).trans_eq
  rw [integral_const,hmass,smul_eq_mul]
  field_simp

/-- Square integrability on the original Gaussian law, before restricting
any seed or replacing any initial kernel by an interpolating predictor. -/
theorem atom_L2 {N : ℕ} {M : Model} {D : ℝ≥0} (hD : M.growth D) (τ : ℝ) :
    MemLp (atom N M τ) 2 gaussianParam := by
  have hpow : MemLp (fun p => weight p^2) 2 gaussianParam := by
    apply (memLp_two_iff_integrable_sq (by unfold weight; fun_prop)).2
    simpa only [← pow_mul] using weight_integrable_pow 4
  apply (hpow.const_mul (‖assemble N‖*envelope D τ)).mono' (measurable_atom N M τ).aestronglyMeasurable
  apply ae_of_all
  intro p
  calc
    _ ≤ ‖assemble N‖ * ‖entries N M τ p‖ := (assemble N).le_opNorm _
    _ ≤ ‖assemble N‖ * (envelope D τ * (weight p)^2) :=
      mul_le_mul_of_nonneg_left (entries_bound (N := N) hD τ p) (norm_nonneg (assemble N))
    _ = _ := by simp [mul_assoc]

@[expose] def populationAtom (N : ℕ) (M : Model) (τ : ℝ) : Operators N :=
  ∫ p, atom N M τ p ∂gaussianParam

@[expose] def empiricalAtom {L : ℕ} (N : ℕ) (M : Model) (τ : ℝ) (z : Fin L → Param) :=
  (L:ℝ)⁻¹ • ∑ j, atom N M τ (z j)

theorem population_assembly {N : ℕ} {M : Model} {D : ℝ≥0} (hD : M.growth D) (τ : ℝ) :
    populationAtom N M τ = assemble N (∫ p, entries N M τ p ∂gaussianParam) := by
  unfold populationAtom atom
  apply (assemble N).integral_comp_comm
  refine ((weight_integrable_pow 2).const_mul (envelope D τ)).mono'
    (measurable_entries N M τ).aestronglyMeasurable (ae_of_all _ fun p => entries_bound hD τ p)

theorem empirical_assembly {L N : ℕ} (M : Model) (τ : ℝ) (z : Fin L → Param) :
    empiricalAtom N M τ z = assemble N ((L:ℝ)⁻¹ • ∑ j, entries N M τ (z j)) := by
  rw [map_smul, map_sum]
  rfl

theorem empirical_initial_entry {L : ℕ} (hL : 0<L) (M : Model) (τ : ℝ)
    (u v : Plane) (z : Fin L → Param) (P Q : Fin L → ℝ → Param)
    (hp : ∀ j, P j 0 = z j) (hq : ∀ j, Q j 0 = reflect (z j)) :
    empirical (SmoothKernelMotion.kick L ^ 2) τ (fun j => M.site (z j) u)
      (fun j => M.site (z j) v) P Q 0 =
      (L:ℝ)⁻¹ * ∑ j, raw M τ (z j) u v := by
  rw [empirical_initial _ _ _ _ _ P Q (by simpa only [hp] using hq),SmoothKernelMotion.kick_sq hL]
  simp only [hp, ← Finset.mul_sum,raw]
  field_simp

theorem angular_integrable {M : Model} {D : ℝ≥0} (hD : M.growth D) (τ : ℝ)
    (p : Param) (y : Plane) (hy : ‖y‖ ≤ 1) :
    Integrable (fun a => raw M τ p (anglePoint a) y) angles := by
  let _ : IsFiniteMeasure angles := by unfold angles; infer_instance
  have hθ : Measurable anglePoint := by unfold anglePoint; fun_prop
  apply (integrable_const (μ := angles) (envelope D τ*(weight p)^2)).mono'
    (raw_measurable M τ measurable_const hθ measurable_const).aestronglyMeasurable
  exact ae_of_all _ fun a => raw_bound hD τ p _ _ (angle_unit a) hy

theorem empirical_initial_operators {L N : ℕ} (hL : 0<L) {M : Model} {D : ℝ≥0}
    (hD : M.growth D) (τ : ℝ) (z : Fin L → Param) (P Q : Fin L → ℝ → Param)
    (hp : ∀ j, P j 0 = z j) (hq : ∀ j, Q j 0 = reflect (z j)) :
    let c := SmoothKernelMotion.kick L ^ 2
    let x := fun j (i : Fin N) => M.site (z j) (circleGrid N i)
    let G := fun i k => empirical c τ (fun j => x j i) (fun j => x j k) P Q 0
    let q := fun i => circleRow c τ (fun a j => M.site (z j) (anglePoint a)) (fun j => x j i) P Q 0
    (gramOp G,rowOp q) = empiricalAtom N M τ z := by
  intro c x G q
  rw [empirical_assembly]
  change assemble N (G,q) = _
  congr 1
  have fsum : (∑ j, entries N M τ (z j)).1 = ∑ j, (entries N M τ (z j)).1 :=
    map_sum (AddMonoidHom.fst _ _) _ _
  have ssum : (∑ j, entries N M τ (z j)).2 = ∑ j, (entries N M τ (z j)).2 :=
    map_sum (AddMonoidHom.snd _ _) _ _
  refine Prod.ext ?_ ?_
  · ext i k
    simp only [Prod.smul_fst,fsum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    exact
      empirical_initial_entry hL M τ (circleGrid N i) (circleGrid N k) z P Q hp hq
  · ext i
    change (1/(2*Real.pi))*(∫ a, empirical c τ _ _ P Q 0 ∂angles) = _
    simp_rw [show ∀ a, empirical c τ (fun j => M.site (z j) (anglePoint a)) (fun j => x j i) P Q 0 =
        (L:ℝ)⁻¹ * ∑ j, raw M τ (z j) (anglePoint a) (circleGrid N i) from fun a =>
          empirical_initial_entry hL M τ _ _ z P Q hp hq]
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => angular_integrable hD τ (z j) _ (grid_unit' N i))]
    simp only [Prod.smul_snd,ssum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    simp only [entries,← Finset.mul_sum]
    ring

/-- The physical, grid-normalized entry before integration over the Gaussian
law. The normalization occurs exactly once in the corresponding operator. -/
@[expose] def gridEntry {N : ℕ} (M : Model) (rate : Bool → ℝ) (k : Entry N) (p : Param) :=
  raw M (rate k.1) p (circleGrid N k.2.1) (circleGrid N k.2.2) / (N:ℝ)

theorem population_gram {N : ℕ} {M : Model} {D : ℝ≥0} (hD : M.growth D)
    (rate : Bool → ℝ) (q : Bool) :
    (populationAtom N M (rate q)).1 = gridOp (population gaussianParam (gridEntry M rate) q) := by
  let I := ∫ p, entries N M (rate q) p ∂gaussianParam
  have hint : Integrable (entries N M (rate q)) gaussianParam :=
    ((weight_integrable_pow 2).const_mul (envelope D (rate q))).mono'
      (measurable_entries N M (rate q)).aestronglyMeasurable
      (ae_of_all _ fun p => entries_bound hD (rate q) p)
  have eval (i j : Fin N) : I.1 i j =
    ∫ p, raw M (rate q) p (circleGrid N i) (circleGrid N j) ∂gaussianParam := by
    let row : (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.proj i
    let ev : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    let pr : Entries N →L[ℝ] ℝ := ev.comp (row.comp (ContinuousLinearMap.fst ℝ _ _))
    exact (pr.integral_comp_comm hint).symm
  have he : (fun i j => I.1 i j / (N:ℝ)) = population gaussianParam (gridEntry M rate) q := by
    funext i j
    rw [eval]
    unfold population gridEntry
    rw [integral_div]
  rw [population_assembly hD]
  change gridOp (fun i j => I.1 i j / (N:ℝ)) = _
  rw [he]

theorem smooth_gridEntry {N : ℕ} (σ : ℝ → ℝ) (hσ : ContDiff ℝ 3 σ) (rate : Bool → ℝ) :
    gridEntry (N:=N) (.smooth σ hσ) rate =
      gridAtom rate (fun i => smoothSite σ hσ (circleGrid N i)) := by
  funext k p
  unfold gridEntry gridAtom raw Model.site
  rfl

theorem frozen_gridEntry (N : ℕ) (rate : Bool → ℝ) :
    gridEntry (N:=N) .frozen rate = frozenAtom rate (circleGrid N) := by
  funext k p
  unfold gridEntry frozenAtom raw Model.site globalFrozen gate
  rfl

end CircleFiniteWidth.SmoothStaticAtom
