module
public import SmoothExistence
public import SmoothEnergy
import all CircleFlowPath
import all CircleInitializationConcentration
import all CircleEscapeBridge
import Mathlib.Tactic

/-! Global measurable physical two-rate networks with smooth site activations,
including frozen linear training sites selected by the initial hemisphere. -/
@[expose] public section
noncomputable section
open Set Real MeasureTheory Filter CircleEscapeBridge CircleFlowPath CircleInitializationConcentration
open CircleFiniteWidth.SmoothEnergy CircleSmoothExistence
namespace CircleFiniteWidth.SmoothNetworkExistence

variable {m N : ℕ}
def field (τ ε : ℝ) (σ : Fin N → Fin m → ℝ → ℝ) (x : Fin N → ℝ×ℝ) (y : Fin N → ℝ)
    (z : State m) := velocity τ (fun i => siteJac ε (σ i) (x i) z) (gridResidual ε σ x y z)

def energy (τ ε : ℝ) (σ : Fin N → Fin m → ℝ → ℝ) (x : Fin N → ℝ×ℝ) (y : Fin N → ℝ)
    (z : State m) := max 1 τ * loss (gridResidual ε σ x y z)

variable {σ : Fin N → Fin m → ℝ → ℝ} (hσ : ∀ i j, ContDiff ℝ 2 (σ i j))
    (τ ε : ℝ) (x : Fin N → ℝ×ℝ) (y : Fin N → ℝ)

include hσ in
theorem residual_smooth (i : Fin N) : ContDiff ℝ 2 (fun z => gridResidual ε σ x y z i) := by
  unfold gridResidual siteOutput pre
  fun_prop (disch := first | apply hσ | assumption)

include hσ in
theorem field_smooth : ContDiff ℝ 1 (field τ ε σ x y) := by
  have hd (i : Fin N) (j : Fin m) : ContDiff ℝ 1 (deriv (σ i j)) := (hσ i j).deriv'
  have hs (i : Fin N) (j : Fin m) : ContDiff ℝ 1 (σ i j) := (hσ i j).of_le (by norm_num)
  have hj (i : Fin N) (k : Coord m) : ContDiff ℝ 1 (fun z => siteJac ε (σ i) (x i) z k) := by
    rcases k with ⟨j,k⟩
    fin_cases k <;> simp [siteJac,pre] <;> fun_prop
  have hr (i : Fin N) : ContDiff ℝ 1 (fun z => gridResidual ε σ x y z i) :=
    (residual_smooth hσ ε x y i).of_le (by norm_num)
  unfold field velocity gradient
  exact contDiff_pi.mpr fun p => by fun_prop

include hσ in
theorem energy_smooth : ContDiff ℝ 2 (energy τ ε σ x y) := by
  have hr := residual_smooth hσ ε x y
  unfold energy loss
  fun_prop

theorem energy_nonneg (z : State m) : 0 ≤ energy τ ε σ x y z := by
  unfold energy loss
  positivity

theorem kinetic_controls (hτ : 0 < τ) (v : State m) : ‖v‖^2 ≤ max 1 τ * kinetic τ v := by
  have hp (k : Coord m) : 0 < rate τ k := by unfold rate; split <;> positivity
  have hle (k : Coord m) : rate τ k ≤ max 1 τ := by unfold rate; split <;> simp
  have pos : 0 ≤ max 1 τ := le_max_of_le_left zero_le_one
  have kn : 0 ≤ kinetic τ v := Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hp k).le
  have b : ‖v‖ ≤ sqrt (max 1 τ * kinetic τ v) := by
    apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2
    intro k
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    calc (v k)^2 = rate τ k*((v k)^2/rate τ k)  := by field_simp [(hp k).ne']
         _ ≤ max 1 τ*((v k)^2/rate τ k) := mul_le_mul_of_nonneg_right (hle k)
               (div_nonneg (sq_nonneg _) (hp k).le)
         _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (s:=Finset.univ)
               (f:=fun l => (v l)^2/rate τ l) (fun l _ => div_nonneg (sq_nonneg _) (hp l).le)
               (Finset.mem_univ k)) pos
  exact ((sq_le_sq₀ (norm_nonneg v) (sqrt_nonneg _)).2 b).trans_eq (sq_sqrt (mul_nonneg pos kn))

include hσ in
theorem energy_field (hτ : 0 < τ) (z : State m) :
    fderiv ℝ (energy τ ε σ x y) z (field τ ε σ x y z) ≤ -(‖field τ ε σ x y z‖^2) := by
  let V := field τ ε σ x y z
  let p := fun s : ℝ => z + s • V
  let r := fun s => gridResidual ε σ x y (p s)
  let J := fun i => siteJac ε (σ i) (x i) z
  have dp : HasDerivAt p V 0 := by simpa [p] using (hasDerivAt_id (0:ℝ)).smul_const V |>.const_add z
  have p0 : p 0 = z := by simp [p]
  have dpk (k : Coord m) : HasDerivAt (fun s => p s k) (V k) 0 :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Coord m => ℝ) k).hasFDerivAt.comp_hasDerivAt 0 dp
  have dr (i : Fin N) : HasDerivAt (fun s => r s i) (pair (J i) V) 0 := by
    simpa only [p0,J,gridResidual,r] using (siteOutput_deriv dpk ε (x i) (σ i)
      (fun j => (hσ i j).differentiable (by norm_num))).sub_const (y i)
  have ds := (HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => (dr i).pow 2).const_mul (1/(2*(N:ℝ)))
  simp only [Pi.pow_apply] at ds
  have lossder : HasDerivAt (fun s => loss (r s)) (-kinetic τ V) 0 := by
    apply ds.congr_deriv
    have hv : V = velocity τ J (gridResidual ε σ x y z) := rfl
    rw [hv,←weighted_descent τ hτ J (gridResidual ε σ x y z),adjoint]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [r,p0]
    ring
  have d1 := lossder.const_mul (max 1 τ)
  have d2 := ((energy_smooth hσ τ ε x y).differentiable (by norm_num) z).hasFDerivAt
  rw [←p0] at d2
  have out : HasDerivAt (fun s => energy τ ε σ x y (p s))
      (fderiv ℝ (energy τ ε σ x y) z V) 0 := by
    have e := d2.comp_hasDerivAt 0 dp
    change HasDerivAt (fun s => energy τ ε σ x y (p s)) (fderiv ℝ (energy τ ε σ x y) (p 0) V) 0 at e
    rwa [p0] at e
  have eq := out.unique d1
  change fderiv ℝ (energy τ ε σ x y) z V ≤ -(‖V‖^2)
  rw [eq,mul_neg]
  exact neg_le_neg (kinetic_controls τ hτ V)

include hσ in
theorem physical_flow_continuous (hτ : 0 < τ) :
    Continuous (fun a : State m × ℝ => flow (field τ ε σ x y) a.1 a.2) :=
  continuous_flow (field_smooth hσ τ ε x y)
    ((energy_smooth hσ τ ε x y).differentiable (by norm_num)) (energy_nonneg τ ε x y)
    (energy_field hσ τ ε x y hτ)

include hσ in
theorem physical_flow_segment (hτ : 0 < τ) (z : State m) {T : ℝ} (hT : 0 ≤ T) :
    Segment (field τ ε σ x y) z T (flow (field τ ε σ x y) z) :=
  flow_segment (field_smooth hσ τ ε x y)
    ((energy_smooth hσ τ ε x y).differentiable (by norm_num)) (energy_nonneg τ ε x y)
    (energy_field hσ τ ε x y hτ) z hT

theorem mirror_continuous (L : ℕ) : Continuous (mirror (L:=L)) := by
  apply continuous_pi
  rintro ⟨j,k⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa [mirror] using (continuous_apply ((i,k) : Coord L))
  · simp only [mirror,Fin.addCases_right]
    split <;> fun_prop

abbrev Mask (N m : ℕ) := Fin N → Fin m → Bool

/-- Strict positive preactivation is the initial active gate. -/
def mask (x : Fin N → ℝ×ℝ) (z : State m) : Mask N m := fun i j => decide (0 < pre z j (x i))

theorem mask_measurable : Measurable (mask (m:=m) x) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  apply measurable_to_bool
  simp only [mask,preimage,mem_singleton_iff,decide_eq_true_eq]
  apply measurableSet_lt measurable_const
  unfold pre
  fun_prop

def linearSite (b : Mask N m) (i : Fin N) (j : Fin m) (u : ℝ) :=
  if b i j then u else 0

theorem linearSite_smooth (b : Mask N m) (i : Fin N) (j : Fin m) :
    ContDiff ℝ 2 (linearSite b i j) := by
  unfold linearSite
  cases b i j <;> simp <;> fun_prop

def frozenFlow (τ ε : ℝ) (x : Fin N → ℝ×ℝ) (y : Fin N → ℝ) (z : State m) (t : ℝ) :=
  flow (field τ ε (linearSite (mask x z)) x y) z t

theorem frozenFlow_measurable (hτ : 0 < τ) :
    Measurable (fun a : State m × ℝ => frozenFlow τ ε x y a.1 a.2) := by
  exact measurable_select ((mask_measurable x).comp measurable_fst)
    measurable_fst measurable_snd (fun b => physical_flow_continuous (linearSite_smooth b) τ ε x y hτ)

theorem frozenFlow_segment (hτ : 0 < τ) (z : State m) {T : ℝ} (ht : 0 ≤ T) :
    Segment (field τ ε (linearSite (mask x z)) x y) z T (frozenFlow τ ε x y z) :=
  physical_flow_segment (linearSite_smooth _) τ ε x y hτ z ht

/-- The full-circle frozen prediction remains Borel jointly in the initial and
trained weights, including at zero initial hidden rows. -/
theorem measurable_frozenReadout : Measurable (fun a : State m × State m => frozenReadout a.1 a.2) := by
  let f := fun (a : (State m × State m) × ℝ) =>
    (∑ j, a.1.2 (j,0)*(if 0 < pre a.1.1 j (cos a.2,sin a.2)
      then pre a.1.2 j (cos a.2,sin a.2) else 0))/sqrt (m:ℝ)
  have mg (j : Fin m) : Measurable (fun a : (State m × State m) × ℝ =>
      if 0 < pre a.1.1 j (cos a.2,sin a.2) then pre a.1.2 j (cos a.2,sin a.2) else 0) := by
    apply Measurable.ite _ _ measurable_const
    · apply measurableSet_lt measurable_const
      unfold pre
      fun_prop
    · unfold pre
      fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  change Measurable (fun z => (∫ t in 0..2*π, f (z,t))/(2*π))
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]
  exact (hf.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 (2*π)))).measurable.div_const _

theorem segment_coordinate_data {F : State m → State m} (hF : Continuous F) {z : State m}
    {T : ℝ} (hT : 0 ≤ T) {p : ℝ → State m} (hp : Segment F z T p) :
    (∀ k, AbsolutelyContinuousOnInterval (fun t => p t k) 0 T) ∧
      ∀ᵐ t, t ∈ uIcc 0 T → ∀ k, HasDerivAt (fun s => p s k) (F (p t) k) t := by
  obtain ⟨K,lip⟩ := hp.lipschitz hF
  rw [←uIcc_of_le hT] at lip
  constructor
  · intro k
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Coord m => ℝ) k).lipschitzWith.comp_absolutelyContinuousOnInterval
      lip.absolutelyContinuousOnInterval
  · filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne T] with t ha hb
    rw [uIcc_of_le hT]
    intro ht k
    have d := (hp.2 t ht).hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne ht.1 ha.symm) (lt_of_le_of_ne ht.2 hb))
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Coord m => ℝ) k).hasFDerivAt.comp_hasDerivAt t d

end CircleFiniteWidth.SmoothNetworkExistence
