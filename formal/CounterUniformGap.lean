import HeadlineSmooth
import CounterModel
import CounterPopulationGram
import Mathlib.Tactic

/-! The bounded smooth counterexample satisfies the same two-rate Gaussian
population coercivity hypothesis as the finite-width bias theorem. Its
classical unnormalized three-node kernel is three times the training operator. -/

noncomputable section
open scoped NNReal Matrix
open MeasureTheory ProbabilityTheory Set Real MirrorParity
open CircleFiniteWidth.ActivationBands CircleFiniteWidth.CounterGeometry
open CircleFiniteWidth.CounterPopulationGram CircleFiniteWidth.SmoothCoercivity
open CircleFiniteWidth.SmoothStaticAtom
namespace CircleFiniteWidth.CounterUniformGap

def model : Model := .smooth sigma sigma_smooth

theorem grid_eq_node (i : Fin 3) : circleGrid 3 i = node i := by
  have e₁ : 2*π/3 = π-π/3 := by ring
  have e₂ : (2*π/3)*2 = π+π/3 := by ring
  fin_cases i <;> norm_num [circleGrid,CircleEscape.gridPoint,node,e₁,e₂,
    Real.cos_sub,Real.sin_sub,Real.cos_add,Real.sin_add,Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring_nf
  rw [show π*(4/3)=π+π/3 by ring,Real.cos_add,Real.sin_add]
  norm_num [Real.cos_pi_div_three,Real.sin_pi_div_three]
  ring

private theorem derivative_bound : ∃ B : ℝ, ∀ z, |deriv sigma z| ≤ B := by
  simpa using sigma_derivatives_bounded 1

private theorem model_growth : ∃ D : ℝ≥0, model.growth D := by
  obtain ⟨B,hB⟩ := derivative_bound
  let D : ℝ≥0 := ⟨max |sigma 0| B, (abs_nonneg _).trans (le_max_left ..)⟩
  refine ⟨D,smooth_growth sigma sigma_smooth D (le_max_left ..) (fun z => ?_)⟩
  exact_mod_cast (show ‖deriv sigma z‖ ≤ (D:ℝ) by rw [Real.norm_eq_abs]; exact (hB _).trans (le_max_right ..))

private theorem dot_eq (x y : Plane) : MirrorParity.dot x y=CounterGeometry.dot x y := by
  unfold MirrorParity.dot CounterGeometry.dot
  ring

private theorem kernel_integral (τ : ℝ) (i j : Fin 3) :
    ∫ p, raw model τ p (node i) (node j) ∂gaussianParam = populationKernel τ i j := by
  let A := fun w : Plane => feature i w * feature j w
  let B := fun w : Plane => deriv sigma (CounterGeometry.dot w (node i)) *
    deriv sigma (CounterGeometry.dot w (node j))
  let g := gaussianReal 0 1
  let c := τ * CounterGeometry.dot (node i) (node j)
  have eq (p : Param) : raw model τ p (node i) (node j) = A p.2 + c*(p.1^2*B p.2) := by
    simp only [raw,model,Model.site,kernel,smoothSite,val,MirrorParity.slope,A,B,c,feature,dot_eq]
    ring
  have hc (i : Fin 3) : Continuous (fun w => CounterGeometry.dot w (node i)) := by
    unfold CounterGeometry.dot
    fun_prop
  have ca : Continuous A := ((sigma_smooth (n:=1)).continuous.comp (hc i)).mul
    ((sigma_smooth (n:=1)).continuous.comp (hc j))
  have cd : Continuous (deriv sigma) := (sigma_smooth (n:=1)).continuous_deriv (by norm_num)
  have cb : Continuous B := (cd.comp (hc i)).mul (cd.comp (hc j))
  obtain ⟨C,hC⟩ := sigma_bounded
  obtain ⟨D,hD⟩ := derivative_bound
  have ia : Integrable A planeLaw := Integrable.of_bound ca.aestronglyMeasurable (C*C) (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,show A w=feature i w*feature j w from rfl,abs_mul]
    exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0)))
  have ib : Integrable B planeLaw := Integrable.of_bound cb.aestronglyMeasurable (D*D) (ae_of_all _ fun w => by
    dsimp [B]
    rw [abs_mul]
    exact mul_le_mul (hD _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hD 0)))
  have hs : Integrable (fun a : ℝ => a^2) g := by
    by_contra h
    have bad := integral_undef h
    rw [show g=gaussianReal 0 1 from rfl,gaussian_second_moment] at bad
    norm_num at bad
  simp_rw [eq]
  change (∫ p, A p.2 + c*(p.1^2 * B p.2) ∂g.prod planeLaw) = _
  have ia' : Integrable (fun p : ℝ × Plane => A p.2) (g.prod planeLaw) :=
    measurePreserving_snd.integrable_comp_of_integrable ia
  have ib' : Integrable (fun p : ℝ × Plane => c*(p.1^2*B p.2)) (g.prod planeLaw) :=
    (hs.mul_prod ib).const_mul c
  rw [integral_add ia' ib',
    integral_fun_snd,integral_const_mul,integral_prod_mul (μ:=g) (ν:=planeLaw) (fun a : ℝ => a^2) B,populationKernel_entry τ i j]
  simp [g,c,A,B,gaussian_second_moment,mul_assoc]

/-- Operator identity, including the empirical-risk factor 1/3. -/
theorem population_eq (τ : ℝ) :
    (populationAtom 3 model τ).1 = gridOp (fun i j => (populationKernel τ i j)/3) := by
  obtain ⟨D,hD⟩ := model_growth
  rw [population_gram hD (fun _ => τ) false]
  congr 1
  funext i j
  unfold SmoothCoercivity.population gridEntry
  simp only [grid_eq_node,integral_div,kernel_integral,Nat.cast_ofNat]

private theorem rayleigh_gap (A : Grid 3 →L[ℝ] Grid 3)
    (hp : ∀ v ≠ 0, 0 < inner ℝ v (A v)) :
    ∃ k : ℝ, 0<k ∧ CircleSmoothStatic.Coercive k A := by
  let Q := fun v : Grid 3 => inner ℝ v (A v)
  have cont : Continuous Q := continuous_id.inner A.continuous
  let e : Grid 3 := EuclideanSpace.single 0 1
  have en : ‖e‖ = 1 := by simp [e]
  have nonempty : (Metric.sphere (0 : Grid 3) 1).Nonempty := ⟨e,by simpa using en⟩
  obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0 : Grid 3) 1).exists_isMinOn nonempty cont.continuousOn
  have un : ‖u‖=1 := by simpa using hu
  refine ⟨Q u,hp u (by intro h; simp [h] at un),?_⟩
  intro v
  by_cases hv : v=0
  · simp [hv]
  have hn : 0<‖v‖ := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have wn : ‖w‖=1 := by simp [w,norm_smul,hn.ne']
  have mem : w∈Metric.sphere (0:Grid 3) 1 := by simpa using wn
  have hmin := hm mem
  have vw : ‖v‖ • w=v := by simp [w,smul_smul,hn.ne']
  calc
    Q u * ‖v‖^2 ≤ Q w * ‖v‖^2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
    _ = inner ℝ (‖v‖ • w) (A (‖v‖ • w)) := by simp [Q,real_inner_smul_left,real_inner_smul_right]; ring
    _ = _ := by rw [vw]

theorem rate_gap {τ : ℝ} (hτ : 0≤τ) :
    ∃ k : ℝ, 0<k ∧ CircleSmoothStatic.Coercive k (populationAtom 3 model τ).1 := by
  rw [population_eq]
  apply rayleigh_gap
  intro v hv
  have hn : (fun i => v i) ≠ 0 := by intro e; apply hv; ext i; exact congrFun e i
  have h := (populationKernel_posDef hτ).dotProduct_mulVec_pos hn
  rw [gridOp_inner (N:=3) (fun i j => populationKernel τ i j / 3) v]
  have eq : quad (fun i j => populationKernel τ i j / 3) (fun i => v i) =
      (star (fun i => v i) ⬝ᵥ ((populationKernel τ) *ᵥ (fun i => v i))) / 3 := by
    simp only [quad,dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum,
      Finset.sum_div]
    ring_nf
  rw [eq]
  exact div_pos h (by norm_num)

theorem gap : ∃ lam : ℝ, 0<lam ∧ SmoothBias.PopulationGap 3 model lam := by
  obtain ⟨a,ha,ha'⟩ := rate_gap (SmoothBias.rate_pos false).le
  obtain ⟨b,hb,hb'⟩ := rate_gap (SmoothBias.rate_pos true).le
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro q v
  cases q
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)).trans (ha' v)
  · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans (hb' v)

/-- The counterexample at N = 3 satisfies the exact smooth-branch hypotheses
in the headline, with the grid target 1 + cos and its actual Gaussian Gram. -/
theorem hypotheses : HeadlineSmooth.boundedDerivatives sigma ∧
    HeadlineSmooth.positiveGram 3 model ∧ HeadlineSmooth.gridMean CounterModel.target=1 := by
  obtain ⟨a,ha⟩ := derivative_bound
  obtain ⟨b,hb⟩ := sigma_derivatives_bounded 2
  obtain ⟨c,hc⟩ := sigma_derivatives_bounded 3
  let D := max 1 (max |sigma 0| (max a (max b c)))
  have d₀ : |sigma 0| ≤ D := (le_max_left ..).trans (le_max_right ..)
  have d : max a (max b c) ≤ D := (le_max_right ..).trans (le_max_right ..)
  have da := (le_max_left a (max b c)).trans d
  have db := (le_max_left b c).trans ((le_max_right a (max b c)).trans d)
  have dc := (le_max_right b c).trans ((le_max_right a (max b c)).trans d)
  obtain ⟨k,hk,coer⟩ := gap
  refine ⟨⟨D,le_max_left ..,d₀,fun z => (ha z).trans da,?_,?_⟩,?_,?_⟩
  · intro z
    simpa only [show 2=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one] using (hb z).trans db
  · intro z
    simpa only [show 3=2+1 by norm_num,show 2=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one] using
      (hc z).trans dc
  · intro q v hv
    exact (mul_pos hk (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (coer q v)
  · norm_num [HeadlineSmooth.gridMean,CounterModel.target,node,Fin.sum_univ_three]

end CircleFiniteWidth.CounterUniformGap
