module
public import ReLURootConfiguration
public import ReLUFaceSampleWindows
import all ReLUPhysicalRoots
import all ReLUResonanceRoots
import all ReLUPreRelease
import all ReLUMirroredLocalization
import all ReLUUniformTracking
import all ReLUTypicalResidual
import all ReLUFaceSamples
import all CircleFlowPath
import all CircleTangentDrift
import all MirrorParity
import all CircleEscape
import all FiniteKappaMesh
import Mathlib.Tactic

/-! A common measurable sample event for the two resonant three-node faces.
All surviving actual residuals have genuinely distinct roots; their displacements
and both outgoing speed errors vanish along every retained marked subsequence. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleFlowPath CircleTangentDrift
open scoped Topology
namespace CircleFiniteWidth.ReLUSplitEvent
open ReLUExperiment ReLULocalization ReLUMirroredLocalization ReLUUniformTracking
open ReLUPhysicalRoots ReLUResonanceRelease ReLUResonanceRoots ReLUResonance
open ReLUPreRelease ReLURootConfiguration

theorem target_eq : ReLUTargetModes.target 3 1=ReLUPreRelease.target := by
  funext i;simp [ReLUTargetModes.target,ReLUPreRelease.target,MirrorParity.circleGrid,CircleEscape.gridPoint,CircleFiniteMesh.angle]

private theorem root_mono {L : ℕ} (i l : Fin 3) (Z : Trajectories L) {d e : ℝ} (h : d ≤ e) :
    rootEvent d i l Z ⊆ rootEvent e i l Z := by
  rintro z ⟨p,hp,fp,hp'⟩
  exact ⟨p,⟨(sub_le_sub_left h _).trans hp.1,hp.2.trans (by linarith)⟩,fp,hp'⟩

/-- Measurable hulls allow simultaneous exclusion without requiring a
measurable root selector. Probability uses the actual Gaussian seed law. -/
theorem exists_separated (Z : (L : ℕ) → Trajectories L) (phys : ∀ L, Physical ReLUPreRelease.target (Z L))
    (err : ∀δ>0,Tendsto (fun L => (law L).real {z | δ < |fluctuationError (Z L) z|}) atTop (𝓝 0)) :
    ∃ d>0, ∃ G : (L : ℕ)→Set (Sample L), (∀ L,MeasurableSet (G L)) ∧
      Tendsto (fun L => (law L).real (G L)ᶜ) atTop (𝓝 0) ∧
      ∀ L z, z∈G L → ∀ i l, Resonant i l → z∉rootEvent d i l (Z L) := by
  obtain ⟨d,hd,A⟩ := roots_separate_of_prerelease (i:=1) (l:=2) (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨e,he,B⟩ := roots_separate_of_prerelease (i:=2) (l:=1) (Or.inr ⟨rfl,rfl⟩)
  let U := fun L => rootEvent d 1 2 (Z L) ∪ rootEvent e 2 1 (Z L)
  let G := fun L => (toMeasurable (law L) (U L))ᶜ
  refine ⟨min d e,lt_min hd he,G,fun L => (measurableSet_toMeasurable ..).compl,?_,?_⟩
  · apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa only [add_zero] using (A Z phys err).add (B Z phys err))
    intro L;change (law L).real (toMeasurable (law L) (U L))ᶜᶜ ≤ _
    rw [compl_compl,measureReal_def,measure_toMeasurable]
    exact measureReal_union_le _ _
  · intro L z hz i l pair hbad
    apply hz
    apply subset_toMeasurable (law L) (U L)
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (root_mono _ _ _ (min_le_left d e) hbad)
    · exact Or.inr (root_mono _ _ _ (min_le_right d e) hbad)

theorem typical_failure_zero {N : ℕ} [NeZero N] (y : Fin N→ℝ) :
    Tendsto (fun L => (law L).real (typicalSet y L)ᶜ) atTop (𝓝 0) := by
  obtain ⟨C,hC,bd⟩ := typicalSet_failure y 1
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [bd,eventually_gt_atTop (0:ℕ)] with L hb hl
  have n : 0<(L:ℝ) := by exact_mod_cast hl
  exact hb.trans (by rw [pow_one]; apply div_le_div_of_nonneg_left hC n;linarith)

/-- The joint event is measurable at every width and lies inside localization.
Its complement has vanishing probability under the true mirrored seed law. -/
theorem joint_event (Z : (L : ℕ) → Trajectories L) (phys : ∀ L, Physical ReLUPreRelease.target (Z L))
    (err : ∀δ>0,Tendsto (fun L => (law L).real {z | δ < |fluctuationError (Z L) z|}) atTop (𝓝 0)) :
    ∃ d>0, ∃ G : (L : ℕ)→Set (Sample L), (∀ L,MeasurableSet (G L)) ∧
      Tendsto (fun L => (law L).real (G L)ᶜ) atTop (𝓝 0) ∧
      ∀ L z, z∈G L → z∈typicalSet (ReLUTargetModes.target 3 1) L ∧
        ∀ i l, Resonant i l → z∉rootEvent d i l (Z L) := by
  obtain ⟨d,hd,A,mA,pA,hA⟩ := exists_separated Z phys err
  let C := fun L => toMeasurable (law L) (typicalSet ReLUPreRelease.target L)ᶜ
  let G := fun L => A L ∩ (C L)ᶜ
  refine ⟨d,hd,G,fun L => (mA L).inter (measurableSet_toMeasurable ..).compl,?_,?_⟩
  · apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa only [add_zero] using pA.add (typical_failure_zero ReLUPreRelease.target))
    intro L
    change (law L).real (A L ∩ (C L)ᶜ)ᶜ ≤ _
    rw [compl_inter,compl_compl]
    apply (measureReal_union_le (A L)ᶜ (C L)).trans_eq
    simp only [C,measureReal_def,measure_toMeasurable]
  · intro L z hz
    refine ⟨?_,hA L z hz.1⟩
    rw [target_eq]
    by_contra bad
    exact hz.2 (subset_toMeasurable _ _ bad)

def gramError (L : ℕ) := 2*(1/sqrt (widthRoot L))+112*radius ReLUPreRelease.target L
def residualError (L : ℕ) :=
  let k := kernel 3 false
  let B := initialSize ReLUPreRelease.target
  gramError L*(B/contraction 3+B+‖k‖*(B/contraction 3))

theorem error_zero : Tendsto residualError atTop (𝓝 0) := by
  have r : Tendsto (radius ReLUPreRelease.target) atTop (𝓝 0) := tendsto_const_nhds.div_atTop widthRoot_infty
  have s : Tendsto (fun L => 1/sqrt (widthRoot L)) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp widthRoot_infty)
  have g : Tendsto gramError atTop (𝓝 0) := by unfold gramError; simpa only [mul_zero,add_zero] using (s.const_mul 2).add (r.const_mul 112)
  unfold residualError
  simpa only [zero_mul] using g.mul_const (initialSize ReLUPreRelease.target/contraction 3+initialSize ReLUPreRelease.target+
    ‖kernel 3 false‖*(initialSize ReLUPreRelease.target/contraction 3))

theorem error_nn (L : ℕ) : 0 ≤ residualError L := by
  have c := contraction_pos (by decide : 0<3)
  have sz := norm_nonneg (rmsCoordinates (-ReLUPreRelease.target))
  unfold residualError gramError radius radiusFactor initialSize
  positivity

/-- Both residual and a.e. residual derivative are uniformly close to the physical
two-mode solution on the polynomial-probability localization event. -/
theorem typical_tracking : ∀ᶠ L : ℕ in atTop, ∀ Z : Trajectories L, Physical ReLUPreRelease.target Z →
    ∀ z∈typicalSet ReLUPreRelease.target L, ∀ H : ℝ, 0 ≤ H →
      (∀t∈Icc 0 H, ‖rgrid Z z t-modeState (1/2) t‖  ≤  residualError L) ∧
      (∀ᵐ t : ℝ,t∈Icc 0 H → ‖deriv (rgrid Z z) t-deriv (modeState (1/2)) t‖  ≤  residualError L) := by
  let y := ReLUPreRelease.target
  have c := contraction_pos (by decide : 0<3)
  have B : 0  ≤  initialSize y := norm_nonneg _
  have v : 0  ≤  initialSize y/contraction 3 := div_nonneg B c.le
  have rr : Tendsto (radius y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop widthRoot_infty
  have s : Tendsto (fun L => 1/sqrt (widthRoot L)) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp widthRoot_infty)
  have g : Tendsto gramError atTop (𝓝 0) := by unfold gramError; simpa only [mul_zero,add_zero] using (s.const_mul 2).add (rr.const_mul 112)
  filter_upwards [eventually_gt_atTop (0:ℕ),rr.eventually_le_const (by norm_num : (0:ℝ)<1),g.eventually_le_const c]
    with L hL small budget
  intro Z P z hz H hH
  have cert := seed_bounds hL y (show (0:ℝ) ≤ 1/sqrt (widthRoot L) by positivity) hz
  obtain ⟨pos,vel⟩ := physical_tracking (by decide : 3 ≤ 3) (by decide) hL P cert small budget false hH
  rw [exact_modes] at pos vel
  let a := ‖initialOp (N:=3) (SmoothBias.rate false) (initial z)-kernel 3 false‖+112*radius y L
  have aa : a ≤ gramError L := add_le_add (cert.gram false) le_rfl
  have gn : 0 ≤ gramError L := by unfold gramError radius radiusFactor; positivity
  have kn : 0 ≤ ‖kernel 3 false‖ := norm_nonneg _
  have p := mul_le_mul_of_nonneg_right aa v
  have dp := add_le_add (mul_le_mul_of_nonneg_right aa B) (mul_le_mul_of_nonneg_left p kn)
  have cp : a*(initialSize y/contraction 3)  ≤  residualError L := by
    dsimp only [residualError];change _ ≤ gramError L*(initialSize y/contraction 3+initialSize y+‖kernel 3 false‖*(initialSize y/contraction 3))
    exact p.trans (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg kn v]) gn)
  have cd : a*initialSize y+‖kernel 3 false‖*(a*(initialSize y/contraction 3)) ≤ residualError L := by
    apply dp.trans;unfold residualError;change _ ≤ gramError L*(initialSize y/contraction 3+initialSize y+‖kernel 3 false‖*(initialSize y/contraction 3))
    nlinarith only [mul_nonneg gn v]
  exact ⟨fun t ht => (pos t ht).trans cp,vel.mono fun t hh ht => (hh ht).trans cd⟩

def leftSignal {L : ℕ} (l : Fin 3) (Z : Trajectories L) (z : Sample L) := nodeEval l ∘ rgrid Z z
def rightSignal {L : ℕ} (i l : Fin 3) (Z : Trajectories L) (z : Sample L) := otherEval i l ∘ rgrid Z z

structure Roots (f g : ℝ→ℝ) (d B : ℝ) where
  p : ℝ
  q : ℝ
  lt : p<q
  pmem : p∈Icc (T-d) (T+d)
  qmem : q∈Icc (T-d) (T+d)
  perr : |p-T| ≤ B
  qerr : |q-T| ≤ B
  mono_f : StrictMonoOn f (Icc (T-d) (T+d))
  mono_g : StrictMonoOn g (Icc (T-d) (T+d))
  roots : (f p=0 ∧ g q=0) ∨ (g p=0 ∧ f q=0)

/-- The root window can be shrunk to lie before any fixed observation time
after release. Both projected residuals stay close throughout this horizon. -/
theorem roots_on_event {i l : Fin 3} (pair : Resonant i l) {δ H : ℝ} (hδ : 0<δ) (hH : T<H) :
    ∃ d K B m : ℝ, 0 < d ∧ 0 ≤ T-d ∧ T+d ≤ H ∧ 0  ≤  K ∧ 0 < m ∧
      (∀t∈Icc 0 (T-d), R a b t  ≤  -m) ∧ (∀t∈Icc (T+d) H, m ≤ R a b t) ∧
      ∀ᶠ L : ℕ in atTop, ∀ (Z : Trajectories L), Physical ReLUPreRelease.target Z → ∀ z∈typicalSet ReLUPreRelease.target L,
        z∉rootEvent δ i l Z →
        Nonempty (Roots (leftSignal l Z z) (rightSignal i l Z z) d (B*residualError L)) ∧
        (∀t∈Icc 0 H, |leftSignal l Z z t-R a b t|  ≤  K*residualError L ∧ |rightSignal i l Z z t-R a b t|  ≤  K*residualError L) ∧
        K*residualError L ≤ m ∧ K*residualError L ≤ 1 := by
  obtain ⟨d₀,c,hd₀,hc,low,hpop⟩ := population_window rate_orders.1
  let d := min d₀ (min δ (H-T))
  have hd : 0 < d := lt_min hd₀ (lt_min hδ (sub_pos.mpr hH))
  have ds : d ≤ d₀ := min_le_left ..
  have de : d ≤ δ := (min_le_right ..).trans (min_le_left ..)
  have hi : T+d ≤ H := by have : d ≤ H-T := (min_le_right ..).trans (min_le_right ..);linarith
  have lo : 0 ≤ T-d := by linarith only [ds,low]
  let I := Icc (T-d) (T+d)
  have hI : T-d ≤ T+d := by linarith
  obtain ⟨m,hm,left,right⟩ := away_from_root hd lo hi
  let K := max ‖nodeEval l‖ (max ‖otherEval i l‖ ‖proj‖)
  have e1 : ‖nodeEval l‖ ≤ K := le_max_left ..
  have e2 : ‖otherEval i l‖ ≤ K := (le_max_left ..).trans (le_max_right ..)
  have e3 : ‖proj‖ ≤ K := (le_max_right ..).trans (le_max_right ..)
  have nn := (norm_nonneg _).trans e1
  have conv : Tendsto (fun L => K*residualError L) atTop (𝓝 0) := by simpa using error_zero.const_mul K
  refine ⟨d,K,2*K/c,m,hd,lo,hi,nn,hm,left,right,?_⟩
  filter_upwards [typical_tracking,conv.eventually_le_const hm,conv.eventually_le_const (by norm_num : (0:ℝ)<1),
    conv.eventually_le_const (half_pos hc),conv.eventually_lt_const (mul_pos (half_pos hc) hd)] with L track em small v1 v2
  intro Z phys z hz separated
  let r := rgrid Z z
  obtain ⟨po,ve⟩ := track Z phys z hz H ((time_pos rate_orders.1).le.trans hH.le)
  have sub : I ⊆ Icc 0 H := Icc_subset_Icc lo hi
  have ac := (grid_ac (phys.flow false z H ((time_pos rate_orders.1).le.trans hH.le))).mono
    (by rw [uIcc_of_le hI,uIcc_of_le ((time_pos rate_orders.1).le.trans hH.le)];exact sub)
  obtain ⟨F,G,_⟩ := coincidence_at_reference pair hd hc
    (fun t ht => hpop t ⟨by linarith only [ds,ht.1],by linarith only [ds,ht.2]⟩) r ac (error_nn L)
    (fun t ht => po t (sub ht)) (by filter_upwards [ae_restrict_of_ae (μ:=volume) ve,ae_restrict_mem measurableSet_Ioc] with t hv hm;exact hv (sub (Ioc_subset_Icc_self hm)))
    K e1 e2 e3 v1 v2
  obtain ⟨moF,p,hp,pz,pe,_⟩ := F
  obtain ⟨moG,q,hq,qz,qe,_⟩ := G
  have ne : p≠q := by
    rintro rfl
    exact separated ⟨p,⟨by linarith only [de,hp.1],by linarith only [de,hp.2]⟩,pz,qz⟩
  rw [show 2*K*residualError L/c=(2*K/c)*residualError L by ring] at pe qe
  refine ⟨?_,?_,em,small⟩
  · rcases lt_or_gt_of_ne ne with le|le
    · exact ⟨⟨p,q,le,hp,hq,pe,qe,moF,moG,Or.inl ⟨pz,qz⟩⟩⟩
    · exact ⟨⟨q,p,le,hq,hp,qe,pe,moF,moG,Or.inr ⟨qz,pz⟩⟩⟩
  · intro t ht
    have bd (A : V →L[ℝ] ℝ) (hh : ‖A‖ ≤ K) (ref : A ∘ modeState (1/2)=R a b) :
        |A (r t)-R a b t| ≤ K*residualError L := by
      rw [←ref,Function.comp_apply,←map_sub,←Real.norm_eq_abs]
      exact (A.le_opNorm _).trans (mul_le_mul hh (po t ht) (norm_nonneg _) nn)
    exact ⟨bd _ e1 (reflected_forms pair).1,bd _ e2 (reflected_forms pair).2⟩

end CircleFiniteWidth.ReLUSplitEvent
