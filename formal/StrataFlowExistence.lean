module
public import CircleFlowConstruction
public import StrataEndpoint
import all CirclePathSelection
import all CircleLocalContinuation
import all CircleFlowPath
import all CircleInclusionExistence
import Mathlib.Tactic

/-! Global Borel live-ReLU trajectories from arbitrary initial parameters at
any fixed target and any positive hidden rate. We use the pinned bounded-field
existence and compact-prefix gluing theorems. The a priori confinement estimate
comes from the exact arbitrary-label radial inequality. -/
@[expose] public section
noncomputable section
open Set Metric MeasureTheory CircleFlowPath CirclePathSelection CircleInclusionExistence
open CircleLocalContinuation (clip clip_continuous norm_clip clip_eq_self)
open CircleStrataDynamics (widthScale)
open scoped NNReal
namespace CircleStrataFlowExistence

abbrev field {N : ℕ} (m : ℕ) (y : Fin N → ℝ) (τ : ℝ) : State m → Set (State m) :=
  chamberField (circleInput N) y (widthScale m) τ

private theorem branch_continuous (x : Fin N → ℝ × ℝ) (y : Fin N → ℝ) (c τ : ℝ)
    (s : Fin N → Fin m → Bool) : Continuous (fun z => branchVelocity x y c τ z s) := by
  have hrow (i : Fin N) (p : Coord m) :
      Continuous (fun z => row c z (x i) (fun j => if s i j then 1 else 0) p) := by
    rcases p with ⟨j,k⟩
    fin_cases k <;> cases hs : s i j <;> simp [row, pre, hs] <;> fun_prop
  have hr (i : Fin N) : Continuous (fun z : State m => residual x y c z i) := by
    unfold CircleFlowPath.residual output pre
    fun_prop
  apply continuous_pi
  intro p
  unfold branchVelocity velocity gradient
  fun_prop

private theorem regularity {N : ℕ} (m : ℕ) (y : Fin N → ℝ) (τ : ℝ) :
    let F := chamberField (m := m) (circleInput N) y (widthScale m) τ
    (∀ z, (F z).Nonempty ∧ IsCompact (F z) ∧ Convex ℝ (F z)) ∧
    UpperHemicontinuous F ∧
    (∀ K : Set (State m), IsCompact K → IsCompact ({q : State m × State m | q.2 ∈ F q.1} ∩
      Prod.fst ⁻¹' K)) ∧ (∃ v : State m → State m, Measurable v ∧ ∀ z, v z ∈ F z) := by
  dsimp only
  let cell := fun s : Fin N → Fin m → Bool => closure (strictCell (circleInput N) s)
  let vel := fun (s : Fin N → Fin m → Bool) (z : State m) => branchVelocity (circleInput N) y (widthScale m) τ z s
  have hcell (s) : IsClosed (cell s) := isClosed_closure
  have hvel (s) : Continuous (vel s) := branch_continuous _ _ _ _ _
  have cover (z : State m) : ∃ s, z ∈ cell s := exists_incident_chamber _ circleInput_ne_zero z
  refine ⟨?_, upperHemicontinuous_incidentHull cell vel hcell hvel,
    isCompact_incident_graph cell vel hcell hvel,
    exists_measurable_incident_velocity 0 cell vel hcell hvel cover⟩
  intro z
  obtain ⟨s, hs⟩ := cover z
  let V := (fun i => vel i z) '' {i | z ∈ cell i}
  have hf : V.Finite := (toFinite _).image _
  exact ⟨⟨vel s z, subset_convexHull ℝ V ⟨s, hs, rfl⟩⟩,
    hf.isCompact_convexHull ℝ, convex_convexHull ℝ V⟩

private theorem flow_of_derivatives {N m : ℕ} {y : Fin N → ℝ} {τ T : ℝ} {z : ℝ → State m} (hT : 0 ≤ T)
    (ac : ∀ k, AbsolutelyContinuousOnInterval (fun t => z t k) 0 T)
    (incl : ∀ᵐ t : ℝ, t ∈ Icc 0 T → ∃ v ∈ field m y τ (z t), HasDerivAt z v t) :
    IsFlow (circleInput N) y (widthScale m) τ T z := by
  apply isFlow_of_incident ac
  rw [uIcc_of_le hT]
  filter_upwards [incl] with t ht hmem
  obtain ⟨v,hv,hd⟩ := ht hmem
  have e : curveVelocity z t = v := funext (fun k => (hasDerivAt_pi.mp hd k).deriv)
  rw [e]
  exact chamberField_subset_incident _ _ _ _ _ hv

private theorem norm_le_of_kinetic {m : ℕ} (z : State m) {τ : ℝ} (hτ : 0 < τ) :
    ‖z‖ ≤ Real.sqrt ((max 1 τ)*kinetic τ z) := by
  have rp (i : Coord m) : 0 < rate τ i ∧ rate τ i ≤ max 1 τ := by
    unfold rate
    split
    · exact ⟨zero_lt_one,le_max_left ..⟩
    · exact ⟨hτ,le_max_right ..⟩
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have term (k : Coord m) : 0 ≤ (z k)^2/rate τ k := div_nonneg (sq_nonneg _) (rp k).1.le
  have pos : 0 ≤ kinetic τ z := Finset.sum_nonneg fun i _ => term i
  have sum : (z i)^2/rate τ i ≤ kinetic τ z :=
    Finset.single_le_sum (fun k _ => term k) (Finset.mem_univ i)
  have hm : 0 ≤ max 1 τ := hτ.le.trans (le_max_right ..)
  rw [Real.le_sqrt (abs_nonneg _) (mul_nonneg hm pos),sq_abs]
  exact ((div_le_iff₀ (rp i).1).mp sum).trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right (rp i).2 pos)

/-- Uniform confinement of every true finite prefix starting in a seed ball,
with its dependence on the arbitrary labels isolated in their mean square. -/
private theorem radius_on_horizon {N : ℕ} (m : ℕ) (y : Fin N → ℝ) {τ : ℝ} (hτ : 0<τ)
    (a T : ℝ≥0) : ∃ R : ℝ≥0, a < R ∧ ∀ (z : ℝ → State m), ‖z 0‖ ≤ a →
      ∀ t ∈ Icc 0 (T:ℝ), IsFlow (circleInput N) y (widthScale m) τ t z → ‖z t‖ < R := by
  have kc : Continuous (kinetic (m:=m) τ) := by unfold kinetic; fun_prop
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : State m) a).bddAbove_image kc.continuousOn
  let A := (1/(N:ℝ))*∑ i, y i^2
  have hA : 0≤A := by dsimp [A]; positivity
  let M := max (a:ℝ) (Real.sqrt ((max 1 τ)*(K+(T:ℝ)*A)))
  refine ⟨⟨M+1,by dsimp [M]; positivity⟩,?_,?_⟩
  · change (a:ℝ)<M+1
    linarith [show (a:ℝ)≤M from le_max_left ..]
  intro z hx t ht hz
  have init : kinetic τ (z 0) ≤ K := hK (mem_image_of_mem _ (by simpa [mem_closedBall,dist_zero_right] using hx))
  have rad : kinetic τ (z t)-kinetic τ (z 0) ≤ t*A := radial_bound hτ ht.1 hz
  have bound : kinetic τ (z t) ≤ K+(T:ℝ)*A := by linarith [mul_le_mul_of_nonneg_right ht.2 hA]
  have l := (norm_le_of_kinetic (z t) hτ).trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left bound
    (hτ.le.trans (le_max_right 1 τ)))).trans (le_max_right (a:ℝ) _))
  change ‖z t‖ < M+1
  linarith
/-- Uniform actual velocity bounds on compact state balls, obtained from the
compact chamber graph. -/
private theorem velocity_on_ball {N : ℕ} (m : ℕ) (y : Fin N → ℝ) (τ : ℝ) (R : ℝ≥0) :
    ∃ L : ℝ≥0, ∀ z : State m, ‖z‖ ≤ R → ∀ v ∈ field m y τ z, ‖v‖ ≤ L := by
  have graph := (regularity m y τ).2.2.1 _
    (isCompact_closedBall (0 : State m) R)
  obtain ⟨K,hK⟩ := graph.bddAbove_image (f := fun q => ‖q.2‖) continuous_snd.norm.continuousOn
  refine ⟨⟨max K 0,le_max_right _ _⟩,?_⟩
  intro z hz v hv
  apply (le_trans _ (le_max_left _ _))
  exact hK ⟨(z,v), ⟨hv,by simpa [mem_closedBall,dist_zero_right] using hz⟩,rfl⟩

private theorem velocity_bound_on_horizon {N : ℕ} (m : ℕ) (y : Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (a T : ℝ≥0) :
    ∃ L : ℝ≥0, ∀ (z : ℝ → State m), ‖z 0‖ ≤ a → ∀ t ∈ Icc 0 (T:ℝ),
      IsFlow (circleInput N) y (widthScale m) τ t z →
      ∀ v ∈ field m y τ (z t), ‖v‖ ≤ L := by
  obtain ⟨R,_,rad⟩ := radius_on_horizon m y hτ a T
  obtain ⟨L,speed⟩ := velocity_on_ball m y τ R
  exact ⟨L, fun z hz t ht hf => speed _ (rad z hz t ht hf).le⟩



/-- The unmodified chamber inclusion has a trajectory through every prescribed
physical horizon from every seed. The clipped global solution is used only to
construct a witness, and confinement removes the clipping up to T. -/
private theorem exists_on_horizon {N : ℕ} (m : ℕ) (y : Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x : State m) (T : ℝ≥0) :
    ∃ p : C(ℝ≥0,State m), p 0 = x ∧ (∃ L : ℝ≥0, LipschitzWith L p) ∧
      ∀ᵐ t : ℝ, t ∈ Icc 0 (T:ℝ) → ∃ v ∈ field m y τ (realPath p t), HasDerivAt (realPath p) v t := by
  obtain ⟨R,_,rad⟩ := radius_on_horizon m y hτ ‖x‖₊ T
  obtain ⟨L,bound⟩ := velocity_on_ball m y τ R
  let F := field m y τ
  let G := F ∘ clip R
  have reg := regularity m y τ
  have uh : UpperHemicontinuous G := by
    apply upperHemicontinuous_iff_isOpen_preimage_Iic.mpr
    intro U hU
    exact ((upperHemicontinuous_iff_isOpen_preimage_Iic.mp reg.2.1) U hU).preimage (clip_continuous m R)
  obtain ⟨p,hinit,lip,inc⟩ := exists_solution_bounded_field G uh (fun z => (reg.1 (clip R z)).1)
    (fun z => (reg.1 (clip R z)).2.2) (fun z => (reg.1 (clip R z)).2.1.isClosed) L
    (fun z => bound _ (norm_clip R z)) x
  let z := realPath p
  have rlip : LipschitzWith L z := by
    change LipschitzWith L (p ∘ Real.toNNReal)
    simpa only [mul_one] using lip.comp Real.lipschitzWith_toNNReal
  have coord (k : Coord m) : LipschitzWith L (fun t => z t k) :=
    LipschitzWith.of_dist_le_mul (fun s t => (dist_le_pi_dist _ _ k).trans (rlip.dist_le_mul s t))
  have zinit : z 0 = x := by simpa [z,realPath] using hinit
  have confined : ∀ t ∈ Icc 0 (T:ℝ), ‖z t‖ < R := by
    apply CircleFlowTracking.no_first_exit z.continuous.norm.continuousOn
    intro t ht prev
    apply rad z (by simp [zinit]) t ht
    apply flow_of_derivatives ht.1 (fun k => (coord k).lipschitzOnWith.absolutelyContinuousOnInterval)
    filter_upwards [inc t,volume.ae_ne t] with s h hsne hs
    obtain ⟨v,hv,hd⟩ := h hs
    have before : s ∈ Ico 0 t := ⟨hs.1,lt_of_le_of_ne hs.2 hsne⟩
    have clipid := clip_eq_self R (prev s before).le
    exact ⟨v,by change v ∈ F (z s); simpa only [G,Function.comp_apply,show realPath p = z from rfl,clipid] using hv,hd⟩
  refine ⟨p,hinit,⟨L,lip⟩,?_⟩
  filter_upwards [inc T] with t ht ht'
  obtain ⟨v,hv,hd⟩ := ht ht'
  have e := clip_eq_self R (confined t ht').le
  exact ⟨v,by change v ∈ F (z t); simpa only [G,Function.comp_apply,show realPath p = z from rfl,e] using hv,hd⟩

private theorem flow_of_tests {N m : ℕ} {y : Fin N → ℝ} {τ T : ℝ} {p : C(ℝ,State m)}
    (hT : 0 ≤ T) (h : SupportPath (field m y τ) T p) :
    IsFlow (circleInput N) y (widthScale m) τ T p ∧
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → ∃ v ∈ field m y τ (p t), HasDerivAt p v t := by
  have reg := regularity m y τ
  have compact := reg.2.2.1
  obtain ⟨_, hincl⟩ := actual_of_supportPath reg.2.1 (fun z => (reg.1 z).2.2)
    (fun z => (reg.1 z).2.1.isClosed) compact hT h
  obtain ⟨L,hL⟩ := supportPath_lipschitz compact h
  refine ⟨flow_of_derivatives hT (fun k => ?_) hincl, hincl⟩
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := L)
  rw [uIcc_of_le hT]
  exact LipschitzOnWith.of_dist_le_mul fun a ha b hb =>
    (dist_le_pi_dist _ _ k).trans (hL.dist_le_mul a ha b hb)

/-- A Borel choice of complete chamber trajectories exists at any fixed target
and positive hidden rate, from every possible initial state. -/
private theorem exists_borel_global_flow {N : ℕ} (m : ℕ) (y : Fin N → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ f : State m → C(ℝ≥0,State m), @Measurable _ _ inferInstance (borel _) f ∧
      ∀ x, f x 0 = x ∧ ∀ T : ℝ, 0 ≤ T →
        IsFlow (circleInput N) y (widthScale m) τ T (realPath (f x)) ∧
        ∀ᵐ t : ℝ, t ∈ Icc 0 T → ∃ v ∈ field m y τ (realPath (f x) t),
          HasDerivAt (realPath (f x)) v t := by
  let : MeasurableSpace C(ℝ≥0,State m) := borel _
  have : BorelSpace C(ℝ≥0,State m) := ⟨rfl⟩
  let F := field m y τ
  have reg := regularity m y τ
  have finite (x : State m) (k : ℕ) : ∃ p ∈ testedPrefix F k, p 0 = x := by
    obtain ⟨p, hx, ⟨L,hL⟩, hi⟩ := exists_on_horizon m y hτ x (k:ℝ≥0)
    have hreal : LipschitzWith L (realPath p) := by
      change LipschitzWith L (p ∘ Real.toNNReal)
      simpa only [mul_one] using hL.comp Real.lipschitzWith_toNNReal
    exact ⟨p, supportPath_of_inclusion hreal.lipschitzOnWith.absolutelyContinuousOnInterval hi, hx⟩
  have speed (n k : ℕ) : ∃ L : ℝ≥0, ∀ p ∈ testedPrefix F k,
      p 0 ∈ closedBall 0 (n:ℝ) → LipschitzOnWith L p (Iic (k:ℝ≥0)) := by
    obtain ⟨L,hL⟩ := velocity_bound_on_horizon m y hτ n k
    refine ⟨L+1, fun p hp hseed => lipschitz_nonnegTime (lipschitz_of_support_bound hp L ?_)⟩
    intro t ht
    have hi : ‖realPath p 0‖ ≤ (n:ℝ≥0) := by simpa [realPath, mem_closedBall] using hseed
    exact hL (realPath p) hi t ht (flow_of_tests ht.1 (supportPath_mono hp ht.2)).1
  obtain ⟨f,hm,hf⟩ := CircleGlobalGluing.measurable_of_prefixes (0:State m) (testedPrefix F)
    (isClosed_prefix reg.2.1) (prefix_nested F) (prefix_local F) finite speed
  refine ⟨f,hm,fun x => ⟨(hf x).1, fun T hT => ?_⟩⟩
  obtain ⟨k, hk⟩ := exists_nat_ge T
  exact flow_of_tests hT (supportPath_mono ((hf x).2 k) hk)

/-- The selected trajectory follows the essential limiting-gradient Clarke
field for the actual empirical loss. The full-measure gradient identification
uses the original Euclidean parameter coordinates and the weighted rates. -/
theorem exists_borel_global_clarke_flow {N : ℕ} (m : ℕ) (y : Fin N → ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    ∃ f : State m → C(ℝ≥0,State m), @Measurable _ _ inferInstance (borel _) f ∧
      ∀ x, f x 0 = x ∧ ∀ T : ℝ, 0 ≤ T →
        IsFlow (circleInput N) y (widthScale m) τ T (realPath (f x)) ∧
        ∀ᵐ t : ℝ, t ∈ Icc 0 T → ∃ v ∈ essentialGradientHull
          (negativeLossGradient (circleInput N) y (widthScale m) τ) (realPath (f x) t),
          HasDerivAt (realPath (f x)) v t := by
  obtain ⟨f,hm,hf⟩ := exists_borel_global_flow m y hτ
  refine ⟨f,hm, fun x => ⟨(hf x).1, fun T hT => ?_⟩⟩
  obtain ⟨flow, incl⟩ := (hf x).2 T hT
  refine ⟨flow, ?_⟩
  filter_upwards [incl] with t ht hab
  obtain ⟨v,hv,hd⟩ := ht hab
  exact ⟨v,(chamberField_eq_essentialGradientHull _ circleInput_ne_zero _ _ _ _ ▸ hv),hd⟩

/-- A single constant works at every positive width, and at each such width a
Borel family of global Clarke paths from all initial states realizes the bound. -/
theorem exists_borel_live {N : ℕ} (y : Fin N → ℝ) (hN : 0<N) {τ : ℝ} (hτ : 0<τ) :
    ∃ C : ℝ, 0<C ∧ ∀ m : ℕ, 0<m → ∃ f : State m → C(ℝ≥0,State m),
      @Measurable _ _ inferInstance (borel _) f ∧ ∀ x, f x 0 = x ∧
        (∀ T : ℝ, 0≤T → ∀ᵐ t : ℝ, t∈Icc 0 T →
          ∃ v ∈ essentialGradientHull (negativeLossGradient (circleInput N) y (widthScale m) τ)
            (realPath (f x) t), HasDerivAt (realPath (f x)) v t) ∧
        CircleStrataEndpoint.PhysicalEndpoint τ (realPath (f x)) C := by
  obtain ⟨C,hC,est⟩ := CircleStrataEndpoint.live_physical_endpoint y hN hτ
  refine ⟨C,hC,fun m hm => ?_⟩
  obtain ⟨f,mf,hf⟩ := exists_borel_global_clarke_flow m y hτ
  exact ⟨f,mf,fun x => ⟨(hf x).1,fun T ht => ((hf x).2 T ht).2,est m hm _ (fun T ht => ((hf x).2 T ht).1)⟩⟩

end CircleStrataFlowExistence
