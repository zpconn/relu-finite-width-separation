module
public import StrataEndpoint
public import StrataFlowExistence
public import CircleFlowConstruction
public import CircleAngularGeometry
public import CircleFlowMoments
public import SmoothNetworkExistence
import all CircleEscape
import all CircleEscapeBridge
import all CircleFlowPath
import all CircleFlowMoments
import all CircleAngularGeometry
import Mathlib.Tactic

/-! Interpretation of the endpoint theorem for the exact angular test and for
Borel choices of complete Clarke paths. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set CircleFlowPath CircleStrataEndpoint CircleStrataDynamics CircleStrataPalette
open scoped Topology NNReal
namespace CircleStrataEndpointAudit

/-- The live test integral equals the radius formula, including at zero
initial or terminal hidden coordinates. -/
theorem live_radius_mean {m : ℕ} (z : State m) :
    circleReadout (widthScale m) none z=CircleFlowMoments.mean z := by
  rw [circleReadout_live_interval,CircleFlowMoments.mean,←CircleAngularGeometry.real_angular_mean]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp [CircleEscape.output,CircleEscapeBridge.initial,CircleAngularGeometry.point,CircleEscape.feature,
    pre,Complex.inner,Complex.mul_re,div_eq_inv_mul]

set_option maxHeartbeats 2000000 in
/-- A random choice of paths whose integer-time states are Borel has a Borel
endpoint parameter and both unconditional Borel limiting circle means.
The choice of every path and every gate can depend on the whole seed. -/
theorem measurable_endpoints {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {τ C : ℝ}
    (z : Ω → ℝ → State m) (meas : ∀ n : ℕ, Measurable (fun ω => z ω (n:ℝ)))
    (paths : ∀ ω, PhysicalEndpoint τ (z ω) C) :
    ∃ e : Ω → State m, Measurable e ∧
      (∀ ω, Tendsto (z ω) atTop (𝓝 (e ω))) ∧
      Measurable (fun ω => circleReadout (widthScale m) none (e ω)) ∧
      Measurable (fun ω => circleReadout (widthScale m) (some (z ω 0)) (e ω)) ∧
      ∀ ω init, Tendsto (fun t => circleReadout (widthScale m) init (z ω t)) atTop
          (𝓝 (circleReadout (widthScale m) init (e ω))) ∧
        |circleReadout (widthScale m) init (e ω)|≤C*radius m (z ω 0)^37 := by
  choose e lim _ bounds using fun ω => (paths ω).parameters
  have me : Measurable e := measurable_of_tendsto_metrizable (f:=fun (n:ℕ) ω => z ω (n:ℝ)) meas
    (tendsto_pi_nhds.mpr fun ω => (lim ω).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ⟨e,me,lim,(circleReadout_continuous _ none).measurable.comp me,?_,bounds⟩
  have mz : Measurable (fun ω => z ω 0) := by simpa using meas 0
  have eq : (fun ω => circleReadout (widthScale m) (some (z ω 0)) (e ω)) =
      (fun ω => CircleFiniteWidth.SmoothEnergy.frozenReadout (z ω 0) (e ω)) :=
    funext fun ω => circleReadout_frozen_interval _ _
  rw [eq]
  exact (CircleFiniteWidth.SmoothNetworkExistence.measurable_frozenReadout (m:=m)).comp (mz.prodMk me)

/-- For every fixed target and positive hidden rate there is a Borel choice
of actual global Clarke paths, carrying a Borel map both to their limiting
parameters and to their angular predictions. -/
theorem exists_borel_endpoint_map {N : ℕ} (y : Fin N → ℝ) (hn : 0<N) {τ : ℝ} (hτ : 0<τ) :
    ∃ K : ℝ, 0<K ∧ ∀ m : ℕ, 0 < m →
      ∃ (f : State m → C(ℝ≥0,State m)) (e : State m → State m),
      @Measurable _ _ inferInstance (borel _) f ∧ Measurable e ∧
      Measurable (fun s => circleReadout (widthScale m) none (e s)) ∧
      Measurable (fun s => circleReadout (widthScale m) (some s) (e s)) ∧
      ∀ s, f s 0=s ∧
        (∀ T : ℝ,0≤T → ∀ᵐ t, t∈Icc 0 T → ∃ v∈CirclePathSelection.essentialGradientHull
          (CirclePathSelection.negativeLossGradient (circleInput N) y (widthScale m) τ)
            (CircleInclusionExistence.realPath (f s) t), HasDerivAt (CircleInclusionExistence.realPath (f s)) v t) ∧
        PhysicalEndpoint τ (CircleInclusionExistence.realPath (f s)) K ∧
        Tendsto (CircleInclusionExistence.realPath (f s)) atTop (𝓝 (e s)) := by
  obtain ⟨K,hK,H⟩ := CircleStrataFlowExistence.exists_borel_live y hn hτ
  refine ⟨K,hK,fun m hm => ?_⟩
  obtain ⟨f,mf,hf⟩ := H m hm
  let : MeasurableSpace C(ℝ≥0,State m) := borel _
  let : BorelSpace C(ℝ≥0,State m) := ⟨rfl⟩
  let z := fun s t => CircleInclusionExistence.realPath (f s) t
  have meas (n : ℕ) : Measurable (fun s => z s (n:ℝ)) :=
    (continuous_eval_const (Real.toNNReal (n:ℝ)) : Continuous
      (fun p : C(ℝ≥0,State m) => p (Real.toNNReal (n:ℝ)))).measurable.comp mf
  obtain ⟨e,me,el,ml,mz,_⟩ := measurable_endpoints z meas (fun s => (hf s).2.2)
  have eq (s : State m) : z s 0=s := by
    change f s (Real.toNNReal 0)=s
    simpa only [Real.toNNReal_zero] using (hf s).1
  exact ⟨f,e,mf,me,ml,by simpa only [eq] using mz,
    fun s => ⟨(hf s).1,(hf s).2.1,(hf s).2.2,el s⟩⟩

private theorem physical_coord_speed {m : ℕ} {τ : ℝ} (hτ : 0<τ) (v : State m) (p : Coord m) :
    |v p|≤(1+Real.sqrt τ)*Real.sqrt (kinetic τ v) := by
  let d := Real.sqrt τ
  have hd : 0<d := Real.sqrt_pos.mpr hτ
  have u := coord_le_speed (normalize d v) p
  have hcap : factor d p≤1+d := by unfold factor; split <;> linarith
  have eq := congrFun (restore_normalize hd v) p
  calc |v p| = |normalize d v p| *factor d p := by
          conv_lhs => rw [←eq]
          exact (abs_mul _ _).trans (by rw [abs_of_pos (factor_pos hd p)])
       _ ≤ speed (normalize d v)*(1+d) :=
         mul_le_mul u hcap (factor_pos hd p).le (Real.sqrt_nonneg _)
       _ = _ := by rw [speed,kinetic_normalize hτ,mul_comm]

/-- The endpoint theorem's length bound also controls every finite time
with the same degree of polynomial, uniformly over all circle test masks. -/
theorem uniform_circle_readout {m : ℕ} (hm : 0 < m) {τ C : ℝ} (hτ : 0<τ) (hC : 0≤C)
    {z : ℝ → State m} (ac : ∀ T,0≤T → ∀ p, AbsolutelyContinuousOnInterval (fun s => z s p) 0 T)
    (path : PhysicalEndpoint τ z C) {T : ℝ} (ht : 0≤T) (init : Option (State m)) :
    |circleReadout (widthScale m) init (z T)| ≤
      2*(1+(1+Real.sqrt τ)*C)^2 * radius m (z 0)^37 := by
  let R := radius m (z 0)
  let A := 1+Real.sqrt τ
  let v := fun t => Real.sqrt (kinetic τ (curveVelocity z t))
  have hA : 0≤A := by unfold A; positivity
  have hr : 1≤R := radius_one m (z 0)
  have hr0 : 0≤R := zero_le_one.trans hr
  have hl : (∫ t in Ioi 0,v t) ≤ C*R^18 := path.length
  have iv : IntegrableOn v (Ioi 0) := path.integrable
  have sub : Ioc 0 T ⊆ Ioi 0 := fun _ h => h.1
  have coord (p : Coord m) : |z T p - z 0 p|≤A*(C*R^18) := by
    have d := CircleStrataLength.displacement_le ht (ac T ht p)
      ((iv.mono_set sub).const_mul A) (V:= fun t => curveVelocity z t p) (v:=fun t => A*v t) (by
        filter_upwards [ae_restrict_of_ae ((ac T ht p).ae_differentiableAt),
          ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hder hmem
        have hI : t∈uIcc 0 T := by rw [uIcc_of_le ht]; exact ⟨hmem.1.le,hmem.2⟩
        exact ⟨(hder hI).hasDerivAt,physical_coord_speed hτ _ _⟩)
    rw [integral_const_mul] at d
    exact d.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_mono_set iv (ae_of_all _ (fun _ => Real.sqrt_nonneg _)) (Filter.Eventually.of_forall sub)).trans hl) hA)
  have disp : ‖z T-z 0‖≤A*(C*R^18) := (pi_norm_le_iff_of_nonneg (by positivity)).mpr coord
  have h0 : ‖z 0‖≤R := by dsimp [R,radius]; linarith [show (0:ℝ)≤ m by positivity]
  have h18 : R≤R^18 := by simpa using pow_le_pow_right₀ hr (by decide : 1≤18)
  have hz : ‖z T‖ ≤ (1+A*C)*R^18 := by
    calc ‖z T‖ = ‖(z T-z 0)+z 0‖ := by rw [sub_add_cancel]
         _ ≤ ‖z T-z 0‖+‖z 0‖ := norm_add_le _ _
         _ ≤ _ := (add_le_add disp (h0.trans h18)).trans_eq (by ring)
  have hmR : (m:ℝ)≤R := by dsimp [R,radius]; linarith [norm_nonneg (z 0)]
  calc _ ≤ 2*|widthScale m| *(m:ℝ)*‖z T‖^2 := circleReadout_bound _ _ _
       _ ≤ 2*1*R*((1+A*C)*R^18)^2 := by gcongr; exact widthScale_le_one hm
       _ = _ := by dsimp only [A,R]; ring

/-- The physical frozen inclusion has exactly one velocity everywhere,
including zero initial and current hidden rows. -/
theorem frozen_clarke_singleton {N m : ℕ} (X : Fin m → Fin N → Plane) (y : Fin N → ℝ)
    (c τ : ℝ) (z : State m) :
    CirclePathSelection.essentialGradientHull (frozenGradient X y c τ) z={frozenGradient X y c τ z} := by
  let G := frozenGradient X y c τ
  have cont : Continuous G := by
    change Continuous (frozenGradient X y c τ)
    simp_rw [funext (frozenGradient_eq X y c τ)]
    unfold velocity gradient bilRow bilResidual bilOutput dot CircleStrataDynamics.hidden
    fun_prop
  change CirclePathSelection.essentialGradientHull G z={G z}
  apply Set.Subset.antisymm
  · intro d hd
    simp only [CirclePathSelection.essentialGradientHull,mem_iInter] at hd
    apply convexHull_min _ (convex_singleton (G z)) (hd ∅ (by simp))
    intro u hu
    have cl : IsClosed {p : State m × State m | p.2=G p.1} :=
      isClosed_eq continuous_snd (cont.comp continuous_fst)
    exact closure_minimal (fun _ h => by obtain ⟨a,_,rfl⟩ := h; rfl) cl hu
  · intro d hd
    rw [mem_singleton_iff] at hd
    subst d
    simp only [CirclePathSelection.essentialGradientHull,mem_iInter]
    intro B hb
    have dense : Dense Bᶜ := Measure.dense_of_ae (μ:=volume) (by simpa [ae_iff] using hb)
    exact subset_convexHull ℝ _ (image_closure_subset_closure_image
      (continuous_id.prodMk cont) ⟨z,dense z,rfl⟩)

/-- Conversion of the polynomial radius to its Appendix H convention, the
Euclidean norm of the initial normalized (a,w/√τ) coordinates. -/
theorem euclidean_radius {m : ℕ} {τ : ℝ} (hτ : 0<τ) (s : State m) :
    radius m s ≤ (1+Real.sqrt τ)*(1+(m:ℝ)+Real.sqrt (kinetic τ s)) := by
  have h : ‖s‖≤(1+Real.sqrt τ)*Real.sqrt (kinetic τ s) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (physical_coord_speed hτ s)
  unfold radius
  nlinarith [Real.sqrt_nonneg τ,mul_nonneg (Real.sqrt_nonneg τ) (show (0:ℝ) ≤ m by positivity)]

end CircleStrataEndpointAudit
