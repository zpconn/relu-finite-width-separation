module
public import ReLUPreRelease
public import ReLUResonanceRoots
public import ReLUResonanceRelease
import all ReLUPreRelease
import all ReLULocalization
import all ReLUMirroredLocalization
import all ReLUResonance
import all CircleTangentDrift
import all SmoothBias
import Mathlib.Tactic

/-! The finite-width velocity roots in the actual slow three-node experiment.
Their statistical separation reduces to the pre-release antisymmetric error,
with path and derivative localization supplied by the physical uniform theorem. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory CircleFlowPath CircleTangentDrift
open CircleFiniteWidth.ReLUExperiment CircleFiniteWidth.ReLULocalization
open CircleFiniteWidth.ReLUPreRelease CircleFiniteWidth.ReLUResonance
open CircleFiniteWidth.ReLUResonanceRoots CircleFiniteWidth.N3RateData
open scoped Topology
namespace CircleFiniteWidth.ReLUPhysicalRoots

abbrev a := rate0 (1/2)
abbrev b := rate1 (1/2)
abbrev T := zeroTime a b
abbrev V := ReLULocalization.Grid 3
def nodeEval (i : Fin 3) : V →L[ℝ] ℝ := sqrt 3 • EuclideanSpace.proj i
def otherEval (i l : Fin 3) : V →L[ℝ] ℝ := (2:ℝ) • nodeEval i-nodeEval l

theorem node_rms (i : Fin 3) (x : Fin 3 → ℝ) : nodeEval i (rmsCoordinates x)=x i := by
  change sqrt 3*(x i/sqrt (3:ℕ))=_
  norm_num only [Nat.cast_ofNat]
  field_simp

theorem reflected_forms {i l : Fin 3} (res : ReLUResonanceRelease.Resonant i l) :
    nodeEval l ∘ modeState (1/2) = R a b ∧
    otherEval i l ∘ modeState (1/2) = R a b := by
  rcases res with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> funext t <;>
    simp only [Function.comp_apply,modeState,otherEval,sub_apply,
      smul_apply,smul_eq_mul,node_rms] <;>
    simp only [(reflected_modes _ _ t).1,(reflected_modes _ _ t).2] <;> ring

/-- Operator, position and actual derivative tracking gives the corresponding
essential scalar bounds simultaneously for every fixed projection. -/
theorem mapped_tracking (K : V →L[ℝ] ℝ) {r f : ℝ → V} {lo hi e : ℝ}
    (ord : lo≤hi) (ac : AbsolutelyContinuousOnInterval r lo hi)
    (df : ∀ t, DifferentiableAt ℝ f t)
    (pos : ∀t∈Icc lo hi, ‖r t-f t‖≤e)
    (speed : ∀ᵐ t ∂volume.restrict (Ioc lo hi), ‖deriv r t-deriv f t‖≤e) :
    AbsolutelyContinuousOnInterval (K ∘ r) lo hi ∧
    (∀t∈Icc lo hi, |K (r t)-K (f t)|≤‖K‖*e) ∧
    (∀ᵐ t ∂volume.restrict (Ioc lo hi), |deriv (K ∘ r) t-deriv (K ∘ f) t|≤‖K‖*e) := by
  have bd (v w : V) (h : ‖v-w‖≤e) : |K v-K w|≤‖K‖*e := by
    rw [←map_sub,←Real.norm_eq_abs]
    exact (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  refine ⟨K.lipschitzWith.comp_absolutelyContinuousOnInterval ac,fun t ht => bd _ _ (pos t ht),?_⟩
  filter_upwards [speed,ae_restrict_of_ae ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
    ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hs ht hm
  have dr := ht (by rw [uIcc_of_le ord];exact ⟨hm.1.le,hm.2⟩)
  rw [(K.hasFDerivAt.comp_hasDerivAt t dr.hasDerivAt).deriv,
    (K.hasFDerivAt.comp_hasDerivAt t (df t).hasDerivAt).deriv]
  exact bd _ _ hs

/-- For the two resonant signed forms, on the tracking event each zero exists
uniquely with displacement at most 2e/c. Their coincidence puts the scaled
physical projection inside a shrinking interval. -/
theorem coincidence_at_reference {i l : Fin 3} (res : ReLUResonanceRelease.Resonant i l)
    {d c e : ℝ} (hd : 0<d) (hc : 0<c)
    (hpop : ∀t∈Icc (T-d) (T+d), c≤velocity a b t)
    (r : ℝ→V) (hac : AbsolutelyContinuousOnInterval r (T-d) (T+d)) (he : 0≤e)
    (hp : ∀t∈Icc (T-d) (T+d), ‖r t-modeState (1/2) t‖≤e)
    (hs : ∀ᵐ t ∂volume.restrict (Ioc (T-d) (T+d)),
      ‖deriv r t-deriv (modeState (1/2)) t‖ ≤ e)
    (K : ℝ) (hK1 : ‖nodeEval l‖≤K) (hK2 : ‖otherEval i l‖≤K) (hK3 : ‖proj‖≤K)
    (hsm1 : K*e≤c/2) (hsm2 : K*e<c/2*d) :
    let I := Icc (T-d) (T+d)
    let root (L : V →L[ℝ] ℝ) := ∃ p ∈ I, L (r p)=0 ∧ |p-T|≤2*K*e/c ∧
      ∀ q∈I, L (r q)=0 → q=p
    (StrictMonoOn (nodeEval l ∘ r) I ∧ root (nodeEval l)) ∧
      (StrictMonoOn (otherEval i l ∘ r) I ∧ root (otherEval i l)) ∧
      (∀p∈I, nodeEval l (r p)=0 → otherEval i l (r p)=0 → |proj (r T)|≤2*(K*e)^2/c) := by
  intro I root
  have ord : T-d≤T+d := by linarith
  have hT : T∈I := ⟨by linarith,by linarith⟩
  have df (t) : DifferentiableAt ℝ (modeState (1/2)) t := (modeState_deriv false t).differentiableAt
  have form (L : V →L[ℝ] ℝ) (hL : ‖L‖≤K) (eqL : L ∘ modeState (1/2)=R a b) :
      StrictMonoOn (L ∘ r) I ∧ root L := by
    obtain ⟨ac,hx,hv⟩ := mapped_tracking L ord hac df hp hs
    have hroot : L (modeState (1/2) T)=0 := (congrFun eqL T).trans (residual_at_root rate_orders.1)
    have hT' := hx T hT
    rw [hroot,sub_zero] at hT'
    have bd := mul_le_mul_of_nonneg_right hL he
    have pos : ∀ᵐ t ∂volume.restrict (Ioc (T-d) (T+d)), c/2≤deriv (L ∘ r) t := by
      filter_upwards [hv,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t v ht
      rw [eqL,(has_velocity a b t).deriv] at v
      linarith only [(abs_le.mp v).1,hpop t ⟨ht.1.le,ht.2⟩,hsm1,bd]
    have h := stable_zero hd (by linarith : 0<c/2) hsm2 ac pos (hT'.trans bd)
    simpa only [I,root,Function.comp_apply,show K*e/(c/2)=2*K*e/c by ring] using h
  have A := form _ hK1 (reflected_forms res).1
  have B := form _ hK2 (reflected_forms res).2
  refine ⟨A,B,?_⟩
  intro p hpi hp1 hp2
  obtain ⟨s,_,hs0,hdist,hu⟩ := A.2
  have pe := hu p hpi hp1
  subst s
  have zero : proj (r p)=0 := by
    change sqrt 3*((r p) 1-(r p) 2)=0
    change sqrt 3*(r p) l=0 at hp1
    change 2*(sqrt 3*(r p) i)-sqrt 3*(r p) l=0 at hp2
    rcases res with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
  have zf : proj ∘ modeState (1/2)=fun _ => 0 := funext (projected_modes _)
  obtain ⟨ac,_,hv⟩ := mapped_tracking proj ord hac df hp hs
  have bdp : ∀ᵐ t ∂volume.restrict (Ioc (T-d) (T+d)), |deriv (proj ∘ r) t|≤K*e := by
    filter_upwards [hv] with t v
    rw [zf,deriv_const,sub_zero] at v
    exact v.trans (mul_le_mul_of_nonneg_right hK3 he)
  have u := increment_abs ord ac bdp hT hpi
  change |proj (r p)-proj (r T)|≤K*e*|p-T| at u
  rw [zero,zero_sub,abs_neg] at u
  have hK : 0≤K := (norm_nonneg _).trans hK1
  exact u.trans ((mul_le_mul_of_nonneg_left hdist (mul_nonneg hK he)).trans_eq (by ring))


def rgrid {L : ℕ} (Z : Trajectories L) (z : Sample L) (t : ℝ) := gridR target (Z false z t)
def rootEvent {L : ℕ} (d : ℝ) (i l : Fin 3) (Z : Trajectories L) : Set (Sample L) :=
  {z | ∃p∈Icc (T-d) (T+d), nodeEval l (rgrid Z z p)=0 ∧ otherEval i l (rgrid Z z p)=0}

theorem kick_eq (L : ℕ) : ReLUResonanceProbability.kick L = 1/ReLUMirroredLocalization.widthRoot L := by
  simp [ReLUResonanceProbability.kick,ReLUMirroredLocalization.widthRoot,two_mul]
theorem kick_zero : Tendsto ReLUResonanceProbability.kick atTop (𝓝 0) := by
  simpa only [funext kick_eq,one_div,Pi.inv_def] using ReLUMirroredLocalization.widthRoot_infty.inv_tendsto_atTop

/-- A measurable event, uniform in the choice of finite-network Clarke flow,
provides the two localized monotone zeros. A coincidence anywhere in this
fixed neighborhood forces a second-order physical residual difference. -/
theorem physical_root_control {i l : Fin 3} (hres : ReLUResonanceRelease.Resonant i l) :
    ∃ d>0, d<T ∧ ∀ η>0, ∃ D : ℝ, ∀ᶠ L : ℕ in atTop, ∃ G : Set (Sample L), MeasurableSet G ∧
      (law L).real Gᶜ ≤ η ∧ ∀ (Z : Trajectories L), Physical target Z → ∀ z∈G,
      let I := Icc (T-d) (T+d)
      let ε := ReLUResonanceProbability.kick L
      let valid (A : V→L[ℝ] ℝ) := StrictMonoOn (A ∘ rgrid Z z) I ∧
        ∃ p ∈ I, A (rgrid Z z p)=0 ∧ |p-T|≤D*ε ∧ ∀ q∈I, A (rgrid Z z q)=0 → q=p
      valid (nodeEval l) ∧ valid (otherEval i l) ∧
      (z∈rootEvent d i l Z → |proj (rgrid Z z T)/ε| ≤ D*ε) := by
  obtain ⟨d,c,hd,hc,htlo,hpop⟩ := population_window rate_orders.1
  refine ⟨d,hd,by linarith only [htlo],?_⟩
  intro η hη
  obtain ⟨M,hM⟩ := ReLUUniformTracking.tight (by decide : 3≤3) (by decide : Odd 3) target hη
  let K := max ‖nodeEval l‖ (max ‖otherEval i l‖ ‖proj‖)
  have h1 : ‖nodeEval l‖≤K := le_max_left _ _
  have h2 : ‖otherEval i l‖≤K := (le_max_left ..).trans (le_max_right ..)
  have h3 : ‖proj‖≤K := (le_max_right ..).trans (le_max_right ..)
  have hK : 0≤K := (norm_nonneg _).trans h1
  let D₁ := 2*K*(abs M)/c
  let D₂ := 2*(K*(abs M))^2/c
  let D := max D₁ D₂
  have conv : Tendsto (fun L => K*((abs M)*ReLUResonanceProbability.kick L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((kick_zero.const_mul (abs M)).const_mul K)
  refine ⟨D,?_⟩
  filter_upwards [hM,eventually_gt_atTop (0:ℕ),conv.eventually_lt_const (by linarith : 0<c/2),
    conv.eventually_lt_const (mul_pos (by linarith : 0<c/2) hd)] with L hg hL hsmall hnear
  obtain ⟨G,mG,pG,hG⟩ := hg
  refine ⟨G,mG,pG,?_⟩
  intro Z p z hz I ε valid
  have hi : 0≤T+d := by linarith [time_pos rate_orders.1]
  have hε : 0<ε := by change 0<ReLUResonanceProbability.kick L;rw [kick_eq];exact one_div_pos.mpr (ReLUMirroredLocalization.widthRoot_pos hL)
  obtain ⟨_,pos,speed⟩ := hG Z p z hz false (T+d) hi
  rw [exact_modes] at pos speed
  have ebd : M/ReLUMirroredLocalization.widthRoot L ≤ (abs M)*ε := by
    change _≤(abs M)*ReLUResonanceProbability.kick L
    rw [kick_eq,mul_one_div]
    exact div_le_div_of_nonneg_right (le_abs_self _) (ReLUMirroredLocalization.widthRoot_pos hL).le
  let r := rgrid Z z
  have ord : T-d≤T+d := by linarith
  have ac : AbsolutelyContinuousOnInterval r (T-d) (T+d) := by
    apply (grid_ac (p.flow false z (T+d) hi)).mono
    rw [uIcc_of_le ord,uIcc_of_le hi]
    exact Icc_subset_Icc htlo.le le_rfl
  have pos' : ∀t∈I, ‖r t-modeState (1/2) t‖≤(abs M)*ε := fun t ht =>
    (pos t ⟨htlo.le.trans ht.1,ht.2⟩).trans ebd
  have sp' : ∀ᵐ t ∂volume.restrict (Ioc (T-d) (T+d)), ‖deriv r t-deriv (modeState (1/2)) t‖≤(abs M)*ε := by
    filter_upwards [ae_restrict_of_ae speed,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t v ht
    exact (v ⟨htlo.le.trans ht.1.le,ht.2⟩).trans ebd
  obtain ⟨A,B,C⟩ := coincidence_at_reference hres hd hc hpop r ac (mul_nonneg (abs_nonneg _) hε.le)
    pos' sp' K h1 h2 h3 hsmall.le hnear
  have db : 2*K*((abs M)*ε)/c≤D*ε := by
    rw [show 2*K*((abs M)*ε)/c=D₁*ε by dsimp [D₁];ring]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) hε.le
  refine ⟨⟨A.1,?_⟩,⟨B.1,?_⟩,?_⟩
  · obtain ⟨s,hs,hsz,hsd,su⟩ := A.2;exact ⟨s,hs,hsz,hsd.trans db,su⟩
  · obtain ⟨s,hs,hsz,hsd,su⟩ := B.2;exact ⟨s,hs,hsz,hsd.trans db,su⟩
  · rintro ⟨s,hs,hsa,hsb⟩
    rw [abs_div,abs_of_pos hε,div_le_iff₀ hε]
    apply (C s hs hsa hsb).trans
    rw [show 2*(K*((abs M)*ε))^2/c=(D₂*ε)*ε by dsimp [D₂];ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hε.le) hε.le


/-- The error contains only the two explicit Duhamel integrals left after
the initial empirical-Gram source. -/
def fluctuationError {L : ℕ} (Z : Trajectories L) (z : Sample L) :=
  dynamicTerm z Z false T/ReLUResonanceProbability.kick L +
  quadraticTerm z Z false T/ReLUResonanceProbability.kick L

/-- Exact reduction of a common finite-network root anywhere in the
population-root neighborhood to the pre-release Duhamel remainder. -/
theorem roots_separate_of_prerelease {i l : Fin 3} (hres : ReLUResonanceRelease.Resonant i l) :
    ∃ d>0, ∀ Z : (L : ℕ) → Trajectories L, (∀ L, Physical target (Z L)) →
      (∀δ>0, Tendsto (fun L => (law L).real {z | δ < |fluctuationError (Z L) z|}) atTop (𝓝 0)) →
      Tendsto (fun L => (law L).real (rootEvent d i l (Z L))) atTop (𝓝 0) := by
  obtain ⟨d,hd,_,control⟩ := physical_root_control hres
  refine ⟨d,hd,?_⟩
  intro Z hZ hE
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨D,ev⟩ := control (η/2) (by linarith)
  have r0 : Tendsto (fun L => D*ReLUResonanceProbability.kick L) atTop (𝓝 0) := by
    simpa only [mul_zero] using kick_zero.const_mul D
  have small := ReLUResonanceProbability.perturbed_vanishing_ball rate_orders.1 (by norm_num : (0:ℝ)<1/2)
    (fun L => fluctuationError (Z L)) _ r0 hE
  filter_upwards [ev,eventually_gt_atTop (0:ℕ),small.eventually_lt_const (by linarith : 0<η/2)] with L hg hL hsmall
  obtain ⟨G,_,hbad,hg⟩ := hg
  let ε := ReLUResonanceProbability.kick L
  let ball := {z : Sample L | |staticProjection a b (1/2) ε z + fluctuationError (Z L) z| ≤ D*ε}
  have sub : rootEvent d i l (Z L) ⊆ Gᶜ ∪ ball := by
    intro z hz
    by_cases zG : z∈G
    · have incl := (hg (Z L) (hZ L) z zG).2.2 hz
      have eq := physical_decomposition hL (Z L) (hZ L) z ε
      change proj (rgrid (Z L) z T)/ε = staticProjection a b (1/2) ε z +
        dynamicTerm z (Z L) false T/ε + quadraticTerm z (Z L) false T/ε at eq
      apply Or.inr
      change |staticProjection a b (1/2) ε z +
        (dynamicTerm z (Z L) false T/ε + quadraticTerm z (Z L) false T/ε)| ≤ D*ε
      rwa [←add_assoc,←eq]
    · exact Or.inl zG
  have pr := (measureReal_mono (μ:=law L) sub).trans (measureReal_union_le Gᶜ ball)
  change (law L).real ball<η/2 at hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  linarith only [pr,hsmall,hbad]

end CircleFiniteWidth.ReLUPhysicalRoots
