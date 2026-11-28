module
public import SmoothProblem
public import SmoothNetworkExistence
public import SmoothReadout
import all MirrorParity
import all CircleFlowPath
import Mathlib.Tactic

/-! Canonical positive and reflected branches for each independent Gaussian
sample. Strict initial gates determine the frozen training sites. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Real MirrorParity CircleFlowPath CircleSmoothExistence
open CircleFiniteWidth.SmoothEnergy CircleFiniteWidth.SmoothStaticAtom
open CircleFiniteWidth.SmoothGoodDynamics CircleFiniteWidth.SmoothKernelMotion
open CircleFiniteWidth.SmoothReadout
namespace CircleFiniteWidth.SmoothPathsExistence
open CircleFiniteWidth

variable {N L : ℕ}

def unpack {m : ℕ} (p : State m) (j : Fin m) : Param := (p (j,0),p (j,1),p (j,2))
def initial (z : Fin L → Param) := mirror ((sampleEquiv L).symm z)
def seedAt (z : Fin L → Param) (k : Fin (L+L)) : Param := Fin.addCases z z k
def sites (M : Model) (z : Fin L → Param) (k : Fin (L+L)) (i : Fin N) :=
  M.site (seedAt z k) (circleGrid N i)
def acts (M : Model) (z : Fin L → Param) (i : Fin N) (k : Fin (L+L)) := (sites M z k i).act
def odeField (M : Model) (τ : ℝ) (z : Fin L → Param) (y : Fin N → ℝ) :=
  SmoothNetworkExistence.field τ (kick L) (acts M z) (circleGrid N) y
def state (M : Model) (τ : ℝ) (z : Fin L → Param) (y : Fin N → ℝ) :=
  trajectory (odeField M τ z y) (initial z)
def positive (M : Model) (τ : ℝ) (z : Fin L → Param) (y : Fin N → ℝ) (j : Fin L) (t : ℝ) :=
  unpack (state M τ z y t) (Fin.castAdd L j)
def negative (M : Model) (τ : ℝ) (z : Fin L → Param) (y : Fin N → ℝ) (j : Fin L) (t : ℝ) :=
  unpack (state M τ z y t) (Fin.natAdd L j)

@[simp] theorem sites_cast (M : Model) (z : Fin L → Param) (j : Fin L) :
    sites (N:=N) M z (Fin.castAdd L j) = training M z j := by
  funext i
  simp only [sites,seedAt,Fin.addCases_left,training]

@[simp] theorem sites_nat (M : Model) (z : Fin L → Param) (j : Fin L) :
    sites (N:=N) M z (Fin.natAdd L j) = training M z j := by
  funext i
  simp only [sites,seedAt,Fin.addCases_right,training]

theorem training_x (M : Model) (z : Fin L → Param) (j : Fin L) (i : Fin N) :
    (training M z j i).x = circleGrid N i := by cases M <;> rfl

theorem sites_x (M : Model) (z : Fin L → Param) (j : Fin (L+L)) (i : Fin N) :
    (sites M z j i).x = circleGrid N i := by cases M <;> rfl

theorem initial_split (z : Fin L → Param) (j : Fin L) :
    unpack (initial z) (Fin.castAdd L j) = z j ∧ unpack (initial z) (Fin.natAdd L j) = reflect (z j) := by
  let ω := (sampleEquiv L).symm z
  have hz : (ω (j,0),ω (j,1),ω (j,2)) = z j := by
    rw [←sampleEquiv_apply]
    exact congrFun ((sampleEquiv L).apply_symm_apply z) j
  constructor
  · simpa only [unpack,initial,mirror,Fin.addCases_left,ω] using hz
  · simp only [unpack,initial,mirror,Fin.addCases_right]
    simpa [ω] using congrArg reflect hz

theorem acts_smooth (M : Model) (z : Fin L → Param) (i : Fin N) (k : Fin (L+L)) :
    ContDiff ℝ 2 (acts M z i k) := (sites M z k i).smooth.of_le (by norm_num)

theorem state_init (M : Model) {τ : ℝ} (hτ : 0<τ) (z : Fin L → Param) (y : Fin N → ℝ) :
    state M τ z y 0 = initial z := by
  simp only [state,trajectory,le_refl,ite_true]
  exact (SmoothNetworkExistence.physical_flow_segment (acts_smooth M z) _ _ _ _ hτ _ (T:=0) le_rfl).1

theorem state_ode (M : Model) {τ : ℝ} (hτ : 0<τ) (z : Fin L → Param) (y : Fin N → ℝ)
    (t : ℝ) (ht : 0≤t) : HasDerivAt (state M τ z y) (odeField M τ z y (state M τ z y t)) t :=
  trajectory_regular (fun _ h => SmoothNetworkExistence.physical_flow_segment (acts_smooth M z) _ _ _ _ hτ _ h) ht

theorem residual_eq (M : Model) (z : Fin L → Param) (y : Fin N → ℝ) (p : State (L+L)) :
    gridResidual (kick L) (acts M z) (circleGrid N) y p =
      MirrorParity.residual (kick L) (training M z) y (fun j => unpack p (Fin.castAdd L j))
        (fun j => unpack p (Fin.natAdd L j)) := by
  funext i
  simp only [gridResidual,siteOutput,MirrorParity.residual,Fin.sum_univ_add,Finset.sum_add_distrib]
  congr 2
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;>
    simp only [acts,sites_cast,sites_nat,unpack,val,dot,pre,training_x]

theorem jac_eq (M : Model) (z : Fin L → Param) (p : State (L+L)) (i : Fin N) :
    siteJac (kick L) (acts M z i) (circleGrid N i) p =
      jacRow (kick L) (fun k => sites M z k i) (unpack p) := by
  funext k
  rcases k with ⟨j,k⟩
  fin_cases k <;> simp [siteJac,jacRow,acts,unpack,val,MirrorParity.slope,dot,pre,sites_x]

theorem unpack_field (M : Model) (τ : ℝ) (z : Fin L → Param) (y : Fin N → ℝ)
    (p : State (L+L)) (k : Fin (L+L)) :
    unpack (odeField M τ z y p) k = kick L • MirrorParity.field τ
      (MirrorParity.residual (kick L) (training M z) y (fun j => unpack p (Fin.castAdd L j))
        (fun j => unpack p (Fin.natAdd L j))) (sites M z k) (unpack p k) := by
  have h := field_is_network_velocity τ (kick L) (sites M z) (unpack p)
    (gridResidual (kick L) (acts M z) (circleGrid N) y p) k
  simp_rw [←jac_eq M z p] at h
  exact h.trans (by rw [residual_eq])

theorem paths (M : Model) {τ : ℝ} (hτ : 0<τ) (z : Fin L → Param) (y : Fin N → ℝ) :
    Paths M τ z y (positive M τ z y) (negative M τ z y) := by
  have ini := state_init M hτ z y
  refine ⟨fun j => ?_,fun j => ?_,?_,?_⟩
  · simpa only [positive,ini] using (initial_split z j).1
  · simpa only [negative,ini] using (initial_split z j).2
  all_goals
    intro j t ht
    let p := state M τ z y t
    let V := odeField M τ z y p
    have d := state_ode M hτ z y t ht
    have dk (k : Coord (L+L)) : HasDerivAt (fun s => state M τ z y s k) (V k) t :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Coord (L+L) => ℝ) k).hasFDerivAt.comp_hasDerivAt t d
    have du (k : Fin (L+L)) : HasDerivAt (fun s => unpack (state M τ z y s) k) (unpack V k) t :=
      (dk (k,0)).prodMk ((dk (k,1)).prodMk (dk (k,2)))
    have ve (k : Fin (L+L)) : unpack V k = kick L • MirrorParity.field τ
        (rawR M z y (positive M τ z y) (negative M τ z y) t) (sites M z k) (unpack p k) := by
      exact unpack_field M τ z y p k
  · exact (du (Fin.castAdd L j)).congr_deriv (by simpa only [sites_cast,positive,p] using ve (Fin.castAdd L j))
  · exact (du (Fin.natAdd L j)).congr_deriv (by simpa only [sites_nat,negative,p] using ve (Fin.natAdd L j))

theorem hidden_initial (z : Fin L → Param) (k : Fin (L+L)) :
    (unpack (initial z) k).2 = (seedAt z k).2 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simpa only [seedAt,Fin.addCases_left] using congrArg Prod.snd (initial_split z j).1
  · simpa only [seedAt,Fin.addCases_right,reflect_apply] using congrArg Prod.snd (initial_split z j).2

theorem frozen_acts (z : Fin L → Param) :
    acts (N:=N) .frozen z = SmoothNetworkExistence.linearSite
      (SmoothNetworkExistence.mask (circleGrid N) (initial z)) := by
  funext i k u
  have eq : dot (seedAt z k).2 (circleGrid N i) = pre (initial z) k (circleGrid N i) := by
    rw [←hidden_initial]
    rfl
  simp only [acts,sites,Model.site,globalFrozen,frozenSite,eq,
    SmoothNetworkExistence.linearSite,SmoothNetworkExistence.mask,decide_eq_true_eq]
  split <;> simp

theorem state_frozenFlow (τ : ℝ) (z : Fin L → Param) (y : Fin N → ℝ) {t : ℝ} (ht : 0≤t) :
    state .frozen τ z y t = SmoothNetworkExistence.frozenFlow τ (kick L) (circleGrid N) y (initial z) t := by
  simp only [state,trajectory,ht,ite_true,odeField,frozen_acts,SmoothNetworkExistence.frozenFlow]

theorem state_measurable (M : Model) {τ : ℝ} (hτ : 0<τ) (y : Fin N → ℝ) (t : ℝ) (ht : 0≤t) :
    Measurable (fun z : Fin L → Param => state M τ z y t) := by
  have hi : Measurable (initial (L:=L)) :=
    (SmoothNetworkExistence.mirror_continuous L).measurable.comp (sampleEquiv L).symm.measurable
  let g := fun z : Fin L → Param => (initial z,t)
  have hg : Measurable g := hi.prodMk measurable_const
  cases M with
  | smooth φ hφ =>
    have h := SmoothNetworkExistence.physical_flow_continuous
      (m:=L+L) (fun _ _ => hφ.of_le (show (2:WithTop ℕ∞)≤3 by decide))
      τ (kick L) (circleGrid N) y hτ
    have he (z : Fin L → Param) : acts (N:=N) (.smooth φ hφ) z = (fun _ _ => φ) := rfl
    simp only [state,odeField,trajectory,ht,ite_true,he]
    exact h.measurable.comp hg
  | frozen =>
    simp_rw [state_frozenFlow τ _ y ht]
    have hf : Measurable (fun a : State (L+L) × ℝ => SmoothNetworkExistence.frozenFlow τ (kick L) (circleGrid N) y a.1 a.2) :=
      SmoothNetworkExistence.frozenFlow_measurable (m:=L+L) τ (kick L) (circleGrid N) y hτ
    have hm := hf.comp hg
    change Measurable (fun z => SmoothNetworkExistence.frozenFlow τ (kick L) (circleGrid N) y (initial z) t) at hm
    exact hm

theorem unpack_continuous {m : ℕ} (k : Fin m) : Continuous (fun v : State m => unpack v k) := by
  unfold unpack
  fun_prop

theorem positive_measurable (M : Model) {τ : ℝ} (hτ : 0<τ) (y : Fin N → ℝ)
    (j : Fin L) (t : ℝ) (ht : 0≤t) : Measurable (fun z => positive M τ z y j t) := by
  exact (unpack_continuous (Fin.castAdd L j)).measurable.comp (state_measurable M hτ y t ht)

theorem negative_measurable (M : Model) {τ : ℝ} (hτ : 0<τ) (y : Fin N → ℝ)
    (j : Fin L) (t : ℝ) (ht : 0≤t) : Measurable (fun z => negative M τ z y j t) := by
  exact (unpack_continuous (Fin.natAdd L j)).measurable.comp (state_measurable M hτ y t ht)

theorem state_coordinate_data (M : Model) {τ : ℝ} (hτ : 0<τ) (z : Fin L → Param) (y : Fin N → ℝ)
    {T : ℝ} (hT : 0≤T) :
    (∀ k, AbsolutelyContinuousOnInterval (fun t => state M τ z y t k) 0 T) ∧
      ∀ᵐ t, t ∈ uIcc 0 T → ∀ k, HasDerivAt (fun s => state M τ z y s k) (odeField M τ z y (state M τ z y t) k) t := by
  have seg : Segment (odeField M τ z y) (initial z) T (state M τ z y) :=
    ⟨state_init M hτ z y, fun t ht => (state_ode M hτ z y t ht.1).hasDerivWithinAt⟩
  exact SmoothNetworkExistence.segment_coordinate_data
    (SmoothNetworkExistence.field_smooth (acts_smooth M z) _ _ _ _).continuous hT seg

/-- Concatenate the two possibly noncanonical branch trajectories into the
coordinate space of the physical finite network. -/
def join (P Q : Fin L → ℝ → Param) (t : ℝ) : State (L+L) := fun k =>
  let p : Param := Fin.addCases (motive:=fun _ => ℝ → Param) P Q k.1 t
  ![p.1,p.2.1,p.2.2] k.2

theorem unpack_join (P Q : Fin L → ℝ → Param) (t : ℝ) (k : Fin (L+L)) :
    unpack (join P Q t) k = Fin.addCases P Q k t := by
  simp [unpack,join]

theorem unpack_ext {m : ℕ} {u v : State m} (h : ∀ k, unpack u k = unpack v k) : u=v := by
  funext p
  rcases p with ⟨j,k⟩
  fin_cases k
  · exact congrArg Prod.fst (h j)
  · exact congrArg (fun a : Param => a.2.1) (h j)
  · exact congrArg (fun a : Param => a.2.2) (h j)

theorem joined_deriv (M : Model) (τ : ℝ) (z : Fin L → Param) (y : Fin N → ℝ)
    {P Q : Fin L → ℝ → Param} (h : Paths M τ z y P Q) (t : ℝ) (ht : 0≤t) :
    HasDerivAt (join P Q) (odeField M τ z y (join P Q t)) t := by
  let V := odeField M τ z y (join P Q t)
  have branches (j : Fin (L+L)) : HasDerivAt (Fin.addCases P Q j) (unpack V j) t := by
    dsimp only [V]
    rw [unpack_field]
    simp only [unpack_join,Fin.addCases_left,Fin.addCases_right]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa only [Fin.addCases_left,sites_cast,rawR] using h.positive_ode k t ht
    · simpa only [Fin.addCases_right,sites_nat,rawR] using h.negative_ode k t ht
  apply hasDerivAt_pi.2
  rintro ⟨j,k⟩
  have p := branches j
  fin_cases k
  · exact (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt t p
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).hasFDerivAt.comp_hasDerivAt t p
  · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).hasFDerivAt.comp_hasDerivAt t p

theorem paths_eq_canonical (M : Model) {τ : ℝ} (hτ : 0<τ) (z : Fin L → Param) (y : Fin N → ℝ)
    {P Q : Fin L → ℝ → Param} (h : Paths M τ z y P Q) (j : Fin L) (t : ℝ) (ht : 0≤t) :
    P j t = positive M τ z y j t ∧ Q j t = negative M τ z y j t := by
  have init : join P Q 0 = initial z := by
    apply unpack_ext
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [unpack_join,Fin.addCases_left,h.positive_init,(initial_split z j).1]
    · simp only [unpack_join,Fin.addCases_right,h.negative_init,(initial_split z j).2]
  have hj : Segment (odeField M τ z y) (initial z) t (join P Q) :=
    ⟨init,fun u hu => (joined_deriv M τ z y h u hu.1).hasDerivWithinAt⟩
  have hs : Segment (odeField M τ z y) (initial z) t (state M τ z y) :=
    ⟨state_init M hτ z y,fun u hu => (state_ode M hτ z y u hu.1).hasDerivWithinAt⟩
  have eq := hj.unique (SmoothNetworkExistence.field_smooth (acts_smooth M z) _ _ _ _) hs (right_mem_Icc.mpr ht)
  exact ⟨by simpa only [unpack_join,Fin.addCases_left,positive] using congrArg (fun u => unpack u (Fin.castAdd L j)) eq,
    by simpa only [unpack_join,Fin.addCases_right,negative] using congrArg (fun u => unpack u (Fin.natAdd L j)) eq⟩

end CircleFiniteWidth.SmoothPathsExistence
