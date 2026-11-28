module
public import SmoothProblem
public import SmoothReadout
public import SmoothStaticTaylor
public import SmoothBootstrap
import all SmoothBootstrap
import all SmoothProblem
import all SmoothStaticAtom
import all SmoothStaticTaylor
import all MirrorParity
import all SmoothDuhamel
import all SmoothKernelMotion
import all MirroredMoments
import all CircleTangentDrift
import Mathlib.Tactic

/-! Pathwise comparison of the true mirrored output with its own frozen
empirical predictor on the coercive event. -/
public section
noncomputable section
open Real MeasureTheory Filter Set MirrorParity CircleTangentDrift CircleSmoothJets CircleSmoothDuhamel
open CircleFiniteWidth.SmoothKernelMotion CircleFiniteWidth.SmoothStaticAtom CircleFiniteWidth.MirroredMoments
open scoped Topology NNReal
namespace CircleFiniteWidth.SmoothGoodDynamics

theorem growth_of_jets {M : Model} {D : ℝ≥0} (h : jets M D) : M.growth D := by
  intro p x hx
  have xx : |x.1|≤1 ∧ |x.2|≤1 := ⟨(le_max_left ..).trans hx,(le_max_right ..).trans hx⟩
  exact ⟨(h p x xx.1 xx.2).zero,(h p x xx.1 xx.2).d1⟩

private theorem moment_pos {L : ℕ} (z : Fin L → Param) (n : ℕ) : 0≤ moment n z := by
  unfold moment weight; positivity

private theorem kernel_integrable {L : ℕ} (M : Model) (τ : ℝ) (z : Fin L → Param)
    (v : Fin L → Site) (P Q : Fin L → ℝ → Param) (t : ℝ) :
    Integrable (fun a => empirical ((kick L)^2) τ (query M z a) v P Q t) angles := by
  have atom (j : Fin L) (p : Param) : Integrable (fun a => kernel τ (query M z a j) (v j) p) angles := by
    cases M with
    | smooth σ h => exact SmoothReadout.smooth_kernel_integrable τ σ h (v j) p
    | frozen => exact SmoothReadout.frozen_kernel_integrable τ (z j).2 (v j) p
  exact (integrable_finsetSum Finset.univ (fun j _ => (atom j (P j t)).add (atom j (Q j t)))).const_mul _

variable {N L : ℕ} {M : Model} {τ : ℝ} {z : Fin L → Param} {y : Fin N → ℝ}
  {P Q : Fin L → ℝ → Param}

theorem Paths.start (s : Paths M τ z y P Q) :
    rawR M z y P Q 0 = -y ∧ readout M z P Q 0=0 := by
  constructor
  · funext i
    simp [rawR,MirrorParity.residual,s.positive_init,s.negative_init]
  · simp [readout,angularOutput,output,s.positive_init,s.negative_init]

theorem Paths.draw_residual (s : Paths M τ z y P Q) {t : ℝ} (ht : 0≤t) :
    HasDerivAt (fun u => rmsCoordinates (rawR M z y P Q u))
      (-(gramOp (gridGram (N:=N) M τ z P Q t)) (rmsCoordinates (rawR M z y P Q t))) t :=
  grid_ode τ (kick L) (training M z) y P Q (fun j => s.positive_ode j t ht) (fun j => s.negative_ode j t ht)

theorem Paths.draw_readout (s : Paths M τ z y P Q) {t : ℝ} (ht : 0≤t) :
    HasDerivAt (readout M z P Q)
      (-(rowOp (meanRow (N:=N) M τ z P Q t)) (rmsCoordinates (rawR M z y P Q t))) t := by
  cases M with
  | smooth σ h =>
    exact SmoothReadout.smooth_angular_ode τ (kick L) σ h _ _ P Q
      (fun j => s.positive_ode j t ht) (fun j => s.negative_ode j t ht)
  | frozen =>
    exact SmoothReadout.frozen_angular_ode τ (kick L) (fun j => (z j).2) _ _ P Q
      (fun j => s.positive_ode j t ht) (fun j => s.negative_ode j t ht)

private theorem raw_cont (s : Paths M τ z y P Q) {T : ℝ} : ContinuousOn (rawR M z y P Q) (Icc 0 T) := by
  apply continuousOn_pi.mpr
  intro i t ht
  exact ((output_ode τ (kick L) (fun j => training M z j i) (training M z) (rawR M z y P Q t) P Q
    (fun j => s.positive_ode j t ht.1) (fun j => s.negative_ode j t ht.1)).sub_const (y i)).continuousAt.continuousWithinAt

/-- Initial-moment control propagates to both moving operators. -/
theorem uniform_motion (hN : 0<N) (τ D : ℝ) (hD : 1≤D) (model : jets M D) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ {L : ℕ} (_hL : 0<L) {z : Fin L → Param} {y : Fin N → ℝ}
      {P Q : Fin L → ℝ → Param} (_s : Paths M τ z y P Q) (T U : ℝ),
      0≤T → 0≤U → residualArea (rawR M z y P Q) T ≤ U → |kick L| *A*U≤1/2 →
      let E := (54*A*B*U^2)*moment 4 z/(2*L)
      ‖gramOp (gridGram (N:=N) M τ z P Q T)-gramOp (gridGram (N:=N) M τ z P Q 0)‖≤E ∧
      ‖rowOp (meanRow (N:=N) M τ z P Q T)-rowOp (meanRow (N:=N) M τ z P Q 0)‖≤E := by
  obtain ⟨A,B,K,hA,hB,_,jet⟩ := uniform_site_bounds N τ D hD
  refine ⟨A,B,hA,hB,?_⟩
  intro L hL z y P Q s T U hT hU area small E
  let x := training (N:=N) M z
  have tr (j i) := model (z j) (circleGrid N i) (grid_coordinates i).1 (grid_coordinates i).2
  have qh (a j) := model (z j) (anglePoint a) (angle_coordinates a).1 (angle_coordinates a).2
  have a0 : 0≤residualArea (rawR M z y P Q) T := intervalIntegral.integral_nonneg hT (fun _ _ => norm_nonneg _)
  have e0 : 0≤E := by dsimp [E]; have := moment_pos z 4; positivity
  let row (v : Fin L → Site) (i : Fin N) (t : ℝ) := empirical ((kick L)^2) τ v (fun j => x j i) P Q t
  have bound (v : Fin L → Site) (hv : ∀ j, SiteBounds D (v j)) (i : Fin N) :
      |row v i T-row v i 0| ≤ E := by
    have move := entry hL x v (fun j => x j i) (rawR M z y P Q) P Q hT hA hB (raw_cont s)
      (fun j => by rw [s.positive_init,s.negative_init])
      (fun j t ht => s.positive_ode j t ht.1) (fun j t ht => s.negative_ode j t ht.1)
      (fun j R p => (jet _ _ _ (hv j) (tr j i) (tr j) R p p).1)
      (fun j R p q => (jet _ _ _ (hv j) (tr j i) (tr j) R p q).2.1)
      ((mul_le_mul_of_nonneg_left area (mul_nonneg (abs_nonneg _) hA)).trans small)
    apply move.trans
    simp only [s.positive_init]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 area 2) (by positivity)) (moment_pos _ _)) (by positivity)
  apply operators hN e0
  · intro i k; exact bound (fun j => x j i) (fun j => tr j i) k
  · intro i
    exact circle_entry (query M z) (fun j => x j i) P Q
      (kernel_integrable M τ z _ _ _ 0) (kernel_integrable M τ z _ _ _ T)
      (ae_of_all _ (fun a => bound (query M z a) (qh a) i))

/-- Convert the retained-neuron bootstrap to the coercive operator and sup
residual-area inputs, keeping their physical normalizations. -/
theorem bootstrap_inputs {rates : Bool → ℝ} {k : ℝ} {R : ℕ} {b : Bool}
    (s : Paths M (rates b) z y P Q) (g : SmoothBootstrap.TrainsOn R rates (training M z) y k z) :
    (∀ t≥0, CircleSmoothStatic.Coercive (k/4) (gramOp (gridGram (N:=N) M (rates b) z P Q t))) ∧
    (∀ T≥0, residualArea (rawR M z y P Q) T ≤ ‖(WithLp.toLp 2 (fun i => -y i) : Grid N)‖/(k/4)) := by
  have all (T : ℝ) (hT : 0≤T) := g b T hT P Q s.positive_init s.negative_init
    (fun j t ht => by simpa only [one_div,kick,SmoothBootstrap.gridResidual,rawR,WithLp.ofLp_toLp] using! s.positive_ode j t ht.1)
    (fun j t ht => by simpa only [one_div,kick,SmoothBootstrap.gridResidual,rawR,WithLp.ofLp_toLp] using! s.negative_ode j t ht.1)
  constructor
  · intro t ht
    simpa only [one_div,kick,gridGram,CircleSmoothStatic.Coercive] using! ((all t ht).1 t ⟨ht,le_rfl⟩).2
  · intro T hT
    let r := rawR M z y P Q
    have c := raw_cont (T:=T) s
    have cu : ContinuousOn (fun t => (WithLp.toLp 2 (r t) : Grid N)) (Icc 0 T) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ)).symm.continuous.comp_continuousOn c
    rw [←uIcc_of_le hT] at c cu
    apply (intervalIntegral.integral_mono_on hT c.norm.intervalIntegrable cu.norm.intervalIntegrable
      (fun t _ => SmoothBootstrap.coordinate_norm_le (WithLp.toLp 2 (r t)))).trans
    simpa only [one_div,SmoothBootstrap.gridResidual,rawR,kick,r] using! (all T hT).2

private theorem ac_of_bounded {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f v : ℝ → V} {T C : ℝ} (hT : 0≤T) (hd : ∀t∈Icc 0 T, HasDerivAt f (v t) t)
    (bound : ∀ t∈Icc 0 T, ‖v t‖≤C) : AbsolutelyContinuousOnInterval f 0 T := by
  have lip := (convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (C:=Real.nnabs C) (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht =>
      (show ‖v t‖ ≤ |C| from (bound t ht).trans (le_abs_self C)))
  rw [←uIcc_of_le hT] at lip
  exact lip.absolutelyContinuousOnInterval

private theorem physical_flow (s : Paths M τ z y P Q) {T E : ℝ} (hT : 0≤T)
    (move : ∀t≥0,
      ‖gramOp (gridGram (N:=N) M τ z P Q t)-gramOp (gridGram (N:=N) M τ z P Q 0)‖≤E ∧
      ‖rowOp (meanRow (N:=N) M τ z P Q t)-rowOp (meanRow (N:=N) M τ z P Q 0)‖≤E) :
    FlowOn (fun t => gramOp (gridGram (N:=N) M τ z P Q t)) (fun t => rowOp (meanRow (N:=N) M τ z P Q t))
      (fun t => rmsCoordinates (rawR M z y P Q t)) (readout M z P Q) T := by
  let r := fun t => rmsCoordinates (rawR M z y P Q t)
  let A := fun t => gramOp (gridGram (N:=N) M τ z P Q t)
  let q := fun t => rowOp (meanRow (N:=N) M τ z P Q t)
  have cont : ContinuousOn r (Icc 0 T) := fun t ht => (s.draw_residual ht.1).continuousAt.continuousWithinAt
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have e0 : 0≤E := (norm_nonneg _).trans (move 0 le_rfl).1
  constructor
  · apply ac_of_bounded hT (fun t ht => s.draw_residual ht.1) (C:=(E+‖A 0‖)*b)
    intro t ht
    rw [norm_neg]
    exact ((A t).le_opNorm _).trans (mul_le_mul ((norm_le_norm_sub_add (A t) (A 0)).trans
      (add_le_add (move t ht.1).1 le_rfl)) (hb t ht) (norm_nonneg _) (by positivity))
  · apply ac_of_bounded hT (fun t ht => s.draw_readout ht.1) (C:=(E+‖q 0‖)*b)
    intro t ht
    rw [norm_neg]
    exact ((q t).le_opNorm _).trans (mul_le_mul ((norm_le_norm_sub_add (q t) (q 0)).trans
      (add_le_add (move t ht.1).2 le_rfl)) (hb t ht) (norm_nonneg _) (by positivity))
  · exact ae_of_all _ (fun t ht => ⟨s.draw_residual ht.1,s.draw_readout ht.1⟩)

private theorem static_integral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : V →L[ℝ] V) (q : V →L[ℝ] ℝ) {k : ℝ} (hk : 0<k) (coer : CircleSmoothStatic.Coercive k K)
    (y : V) (T : ℝ) : CircleSmoothStatic.staticAt K q y T =
      (q.comp K.inverse) y-(q.comp K.inverse) (CircleSmoothStatic.residual K y T) := by
  let p := q.comp K.inverse
  have id (v : V) : p (K v)=q v := by
    change q (K.inverse (K v))=q v
    rw [(coer.invertible hk).inverse_apply_eq.mpr rfl]
  have dr (t : ℝ) := CircleSmoothStatic.residual_deriv K y t
  have der (t : ℝ) : HasDerivAt (fun s => -p (CircleSmoothStatic.residual K y s)) (q (CircleSmoothStatic.residual K y t)) t := by
    simpa only [Function.comp_def,map_neg,neg_neg,id] using! (p.hasFDerivAt.comp_hasDerivAt t (dr t)).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
    ((q.continuous.comp (CircleSmoothStatic.residual_contDiff K y).continuous).intervalIntegrable (μ:=volume) 0 T)
  change (∫ t in (0:ℝ)..T, q (CircleSmoothStatic.residual K y t)) = _
  rw [h,CircleSmoothStatic.residual_zero]
  dsimp [p]
  ring

private theorem rms_neg (w : Fin N → ℝ) : rmsCoordinates (-w) = -rmsCoordinates w := by
  ext i;change (-w i)/sqrt N = -(w i/sqrt N);ring

private theorem initial_cap {D : ℝ≥0} (h : M.growth D) (τ : ℝ) (z : Fin L → Param) :
    ‖(empiricalAtom N M τ z).2‖ ≤ (‖assemble N‖*envelope D τ)*moment 2 z := by
  have cap (j : Fin L) : ‖atom N M τ (z j)‖ ≤ ‖assemble N‖*(envelope D τ*weight (z j)^2) :=
    ((assemble N).le_opNorm _).trans (mul_le_mul_of_nonneg_left (entries_bound h τ _) (norm_nonneg _))
  have right : ‖(empiricalAtom N M τ z).2‖ ≤ ‖empiricalAtom N M τ z‖ := le_max_right _ _
  apply right.trans
  unfold empiricalAtom
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum (fun j _ => cap j))) (by positivity)).trans_eq
  simp only [←Finset.mul_sum,moment]
  ring

/-- Uniform finite-time and terminal difference from the same seed's frozen
empirical Gram and row predictor. The constants precede the width, seed,
and physical path. The certified event supplies the coercivity and area inputs. -/
theorem same_seed_comparison (hN : 0<N) (τ : ℝ) (D : ℝ≥0) (hD : 1≤(D:ℝ)) (model : jets M D)
    (y : Fin N → ℝ) (k U : ℝ) (hk : 0<k) (hU : 0≤U) :
    ∃ A C : ℝ, 0≤A ∧ 0≤C ∧ ∀ {L : ℕ} (_hL : 0<L) {z : Fin L → Param}
      {P Q : Fin L → ℝ → Param} (_s : Paths M τ z y P Q),
      |kick L| *A*U≤1/2 →
      (∀ T≥0, residualArea (rawR M z y P Q) T≤U) →
      (∀ t≥0, CircleSmoothStatic.Coercive k (gramOp (gridGram (N:=N) M τ z P Q t))) →
      Tendsto (readout M z P Q) atTop (𝓝 (endpoint M z P Q)) ∧
      ∀ time : Option ℝ, CircleSmoothStatic.admissible time →
        |time.elim (endpoint M z P Q) (readout M z P Q) -
          CircleSmoothStatic.observable (rmsCoordinates y) time (empiricalAtom N M τ z)| ≤
          C*((1+moment 2 z)*moment 4 z)/(2*L) := by
  obtain ⟨A,B,hA,hB,move⟩ := uniform_motion hN τ D hD model
  let H := ‖assemble N‖*envelope D τ
  let R := ‖rmsCoordinates y‖/k
  let F := 54*A*B*U^2
  have hH : 0≤H := by dsimp [H,envelope];positivity
  have hR : 0≤R := by dsimp [R];positivity
  have hF : 0≤F := by dsimp [F];positivity
  refine ⟨A,(1+2*(H/k))*F*R,hA,by positivity,?_⟩
  intro L hL z P Q s small area gap
  let K := gramOp (gridGram (N:=N) M τ z P Q 0)
  let q₀ := rowOp (meanRow (N:=N) M τ z P Q 0)
  let p := q₀.comp K.inverse
  let Y := readout M z P Q
  let r := fun t => rmsCoordinates (rawR M z y P Q t)
  let Y0 := rmsCoordinates y
  let E := F*moment 4 z/(2*L)
  have hE : 0≤E := by dsimp [E];have := moment_pos z 4;positivity
  have Kgap : CircleSmoothStatic.Coercive k K := gap 0 le_rfl
  have movement (t : ℝ) (ht : 0≤t) := move hL s t U ht hU (area t ht) small
  have capP : ‖p‖≤(H/k)*moment 2 z := by
    have op := empirical_initial_operators (N:=N) hL (growth_of_jets model) τ z P Q s.positive_init s.negative_init
    have cap : ‖q₀‖ ≤ H*moment 2 z := by
      change ‖(K,q₀).2‖ ≤ _
      change (K,q₀)=empiricalAtom N M τ z at op
      rw [op];exact initial_cap (growth_of_jets model) τ _
    exact (q₀.opNorm_comp_le _).trans ((mul_le_mul cap (Kgap.inverse_bound hk) (norm_nonneg _) (mul_nonneg hH (moment_pos _ _))).trans_eq (by ring))
  have identity : p.comp K=q₀ := by
    ext v
    change q₀ (K.inverse (K v))=q₀ v
    rw [(Kgap.invertible hk).inverse_apply_eq.mpr rfl]
  have zero : r 0 = -Y0 := by change rmsCoordinates (rawR M z y P Q 0)=_;rw [s.start.1,rms_neg]
  have nor : ‖r 0‖/k=R := by rw [zero,norm_neg]
  have flow (t : ℝ) (ht : 0≤t) := physical_flow (E:=E) s ht movement
  have closed := terminal_comparison (e:=E) (d:=E) hk hE hE flow K p (fun t ht => gap t ht (r t))
    (fun t ht => by rw [norm_sub_rev];exact (movement t ht).1)
    (fun t ht => by rw [identity];exact (movement t ht).2)
  have static : (K,q₀) = empiricalAtom N M τ z :=
    empirical_initial_operators hL (growth_of_jets model) τ z P Q s.positive_init s.negative_init
  have budget : (E+2*‖p‖*E)*R ≤ (1+2*(H/k))*F*R*((1+moment 2 z)*moment 4 z)/(2*L) := by
    have cap : 1+2*‖p‖ ≤ (1+2*(H/k))*(1+moment 2 z) := by
      nlinarith [moment_pos z 2,div_nonneg hH hk.le]
    calc
      _ = (1+2*‖p‖)*(E*R) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right cap (mul_nonneg hE hR)).trans_eq (by dsimp [E];ring)
  refine ⟨closed.2.2.1,?_⟩
  intro time ht
  rw [←static]
  cases time with
  | none =>
    have hh := closed.2.2.2
    change |terminal Y-(Y 0-p (r 0))| ≤ (E+‖p‖*E)*(‖r 0‖/k) at hh
    rw [nor,show Y 0=0 from s.start.2,zero,map_neg,sub_neg_eq_add,zero_add] at hh
    apply hh.trans
    exact (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (norm_nonneg p) hE]) hR).trans budget
  | some T =>
    let base := CircleSmoothStatic.residual K Y0
    have fAC : AbsolutelyContinuousOnInterval (fun t => -base t) 0 T :=
      (CircleSmoothStatic.residual_contDiff K Y0).contDiffOn.absolutelyContinuousOnInterval.fun_neg
    have dh (t : ℝ) : HasDerivAt (fun t => -base t) (-K (-base t)) t := by
      simpa only [map_neg] using! (CircleSmoothStatic.residual_deriv K Y0 t).neg
    have start : r 0= -base 0 := by rw [zero];simp [base]
    have bound := readout_comparison (e:=E) (d:=E) ht hk hk.le hE hE (flow T ht) K p (fun t => -base t) fAC
      start (fun t _ => dh t) (fun t hmem => gap t hmem.1 (r t)) Kgap
      (fun t hmem => by rw [norm_sub_rev];exact (movement t hmem.1).1)
      (fun t hmem => by rw [identity];exact (movement t hmem.1).2)
    change |Y T-(Y 0-p (r 0)+p (-base T))| ≤ (E+2*‖p‖*E)*(‖r 0‖/k) at bound
    rw [nor,show Y 0=0 from s.start.2,zero,map_neg,map_neg] at bound
    change |Y T-CircleSmoothStatic.staticAt K q₀ Y0 T|≤_
    rw [static_integral K q₀ hk Kgap]
    apply le_trans _ budget
    simpa only [sub_neg_eq_add,zero_add,←sub_eq_add_neg,p,base] using bound

/-- On every sufficiently wide realization of the bounded-neuron coercivity
event, every physical solution obeys the same static comparison at every time,
including interpolation. -/
theorem comparison_on_trainsOn (hN : 0<N) (rates : Bool → ℝ) (b : Bool) (D : ℝ≥0)
    (hD : 1≤(D:ℝ)) (model : jets M D) (y : Fin N → ℝ) (lam : ℝ) (hl : 0<lam) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ L : ℕ in atTop, ∀ (R : ℕ) {z : Fin L → Param}
      {P Q : Fin L → ℝ → Param}, Paths M (rates b) z y P Q →
      SmoothBootstrap.TrainsOn R rates (training M z) y lam z →
      Tendsto (readout M z P Q) atTop (𝓝 (endpoint M z P Q)) ∧
      ∀ time : Option ℝ, CircleSmoothStatic.admissible time →
        |time.elim (endpoint M z P Q) (readout M z P Q) -
          CircleSmoothStatic.observable (rmsCoordinates y) time (empiricalAtom N M (rates b) z)| ≤
          C*((1+moment 2 z)*moment 4 z)/(2*L) := by
  let Y := ‖(WithLp.toLp 2 (fun i => -y i) : Grid N)‖
  let U := Y/(lam/4)
  have u0 : 0≤U := div_nonneg (norm_nonneg _) (by positivity)
  obtain ⟨A,C,hA,hC,compare⟩ := same_seed_comparison hN (rates b) D hD model y (lam/4) U (by positivity) u0
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),SmoothBootstrap.eventually_small (N:=N) A 0 0 Y lam] with L hL hs
  intro R z P Q s g
  have inp := bootstrap_inputs s g
  apply compare hL s _ inp.2 inp.1
  apply (mul_le_mul_of_nonneg_left (show U≤1+U by linarith) (mul_nonneg (abs_nonneg (kick L)) hA)).trans
  simpa only [kick,one_div,U] using hs.1

end CircleFiniteWidth.SmoothGoodDynamics
