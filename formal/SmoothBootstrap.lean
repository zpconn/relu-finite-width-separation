module
public import SmoothCoercivity
public import MirrorDrift
public import SmoothDuhamel
import all SmoothCoercivity
import all SmoothDuhamel
import all MirrorParity
import all CircleTangentDrift
import Mathlib.Tactic

/-! The retained neurons are chosen only once. On a small accumulated
residual budget their parameters stay close to initialization. A first
passage argument closes the budget on the whole physical time interval. -/
public section
noncomputable section
open Real Set MeasureTheory Filter MirrorParity
open scoped Topology
open CircleFiniteWidth.SmoothCoercivity
namespace CircleFiniteWidth.SmoothBootstrap

abbrev Grid (N : ℕ) := EuclideanSpace ℝ (Fin N)

def atom {N : ℕ} (τ : ℝ) (s : Fin N → Site) (p : Param) (i j : Fin N) :=
  kernel τ (s i) (s j) p/(N:ℝ)

def assembled {N m : ℕ} (τ : ℝ) (s : Fin m → Fin N → Site) (p : Fin m → Param)
    (keep : Fin m → Bool) (i j : Fin N) :=
  (∑ k, if keep k then atom τ (s k) (p k) i j else 0)/(m:ℝ)

private theorem rank_one_sum {N : ℕ} (v h : Fin N → ℝ) :
    (∑ i, ∑ j, v i * h i * (v j * h j))=(∑ i, v i*h i)^2 := by
  simp only [← Finset.mul_sum,←Finset.sum_mul,pow_two]

theorem atom_psd {N : ℕ} {τ : ℝ} (hτ : 0≤τ) (s : Fin N → Site) (p : Param) (v : Fin N → ℝ) :
    0≤quad (atom τ s p) v := by
  let H := fun i => val (s i) p.2
  let X := fun i => slope (s i) p.2*(s i).x.1
  let Y := fun i => slope (s i) p.2*(s i).x.2
  have eq (i j : Fin N) : v i*atom τ s p i j*v j =
      (v i*H i*(v j*H j)+τ*p.1^2*(v i*X i*(v j*X j))+τ*p.1^2*(v i*Y i*(v j*Y j)))/(N:ℝ) := by
    unfold atom kernel dot H X Y;ring
  simp only [quad,eq,←Finset.sum_div,Finset.sum_add_distrib]
  have pull (h : Fin N → ℝ) :
      (∑ i, ∑ j, τ*p.1^2*(v i*h i*(v j*h j)))=τ*p.1^2*(∑ i, v i*h i)^2 := by
    simp only [←Finset.mul_sum,←Finset.sum_mul,pow_two]
  rw [rank_one_sum,pull,pull]
  positivity

theorem assembled_quadratic {N m : ℕ} (τ : ℝ) (s : Fin m → Fin N → Site)
    (p : Fin m → Param) (keep : Fin m → Bool) (v : Fin N → ℝ) :
    quad (assembled τ s p keep) v =
      (∑ k, if keep k then quad (atom τ (s k) (p k)) v else 0)/(m:ℝ) := by
  classical
  calc
    _ = (∑ i, ∑ j, ∑ k, if keep k then v i*atom τ (s k) (p k) i j*v j else 0)/(m:ℝ) := by
      unfold quad assembled
      simp only [Finset.sum_div]
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl;intro k _
      cases hk : keep k <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring
    _ = _ := by
      congr 1
      conv_lhs => enter [2,i];rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro k _
      cases keep k <;> simp [quad]

theorem assembled_domination {N m : ℕ} {τ : ℝ} (hτ : 0≤τ) (s : Fin m → Fin N → Site)
    (p : Fin m → Param) (keep : Fin m → Bool) (v : Fin N → ℝ) :
    quad (assembled τ s p keep) v ≤ quad (assembled τ s p (fun _=>true)) v := by
  rw [assembled_quadratic,assembled_quadratic]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum;intro k _
  cases keep k <;> simp only [Bool.false_eq_true,↓reduceIte] <;> first | rfl | exact atom_psd hτ _ _ _

private theorem assembled_move {N m : ℕ} {τ e : ℝ} (s : Fin m → Fin N → Site)
    (p q : Fin m → Param) (keep : Fin m → Bool) (hm : 0<m) (he : 0≤e)
    (h : ∀ k, keep k=true → ∀ i j, |atom τ (s k) (p k) i j - atom τ (s k) (q k) i j|≤e)
    (i j : Fin N) : |assembled τ s p keep i j - assembled τ s q keep i j|≤e := by
  have pm : (0:ℝ)<m := by exact_mod_cast hm
  rw [assembled,assembled,←sub_div,abs_div,abs_of_pos pm,div_le_iff₀ pm,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k : Fin m, e := by
      apply Finset.sum_le_sum;intro k _
      cases hk : keep k
      · simpa using he
      · exact h k hk i j
    _ = _ := by simp [mul_comm]

/-- The plain coordinate sup norm used by the neuron field is dominated
by the Euclidean residual norm used in the dissipative ODE. -/
theorem coordinate_norm_le {N : ℕ} (x : Grid N) : ‖fun i => x i‖≤‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => PiLp.norm_apply_le x i

private theorem clock_integrable {N : ℕ} {T : ℝ} (hT : 0≤T) {r : ℝ → Grid N}
    (hr : ContinuousOn r (Icc 0 T)) :
    IntervalIntegrable (fun t => ‖r t‖) volume 0 T :=
  (uIcc_of_le hT ▸ hr.norm : ContinuousOn (fun t => ‖r t‖) (uIcc 0 T)).intervalIntegrable

/-- A displacement-scale cut on the residual integral is self-improving,
so that the continuous clock never reaches its boundary. -/
theorem continued_coercivity {N m : ℕ} {τ ε T R A B lam : ℝ} (hm : 0<m)
    (sites : Fin m → Fin N → Site) (P : Fin m → ℝ → Param)
    (r : ℝ → Grid N) (keep : Fin m → Bool) (hT : 0≤T) (htau : 0≤τ)
    (hR : 0≤R) (hA : 0≤A) (hB : 0≤B) (hlam : 0<lam)
    (initial : ∀ j, keep j=true → ‖P j 0‖≤R)
    (gap : Coercive (assembled τ sites (fun j => P j 0) keep) (lam/2))
    (hfield : ∀ j u p, ‖field τ u (sites j) p‖ ≤ A*‖u‖*(1+‖p‖))
    (hlip : ∀ j i k p q, ‖p‖≤R+1 → ‖q‖≤R+1 →
      |atom τ (sites j) p i k-atom τ (sites j) q i k| ≤ B*‖p-q‖)
    (pode : ∀ j t, t∈Icc 0 T → HasDerivAt (P j)
      (ε • field τ (fun i => r t i) (sites j) (P j t)) t)
    (rac : AbsolutelyContinuousOnInterval r 0 T)
    (rode : ∀ t∈Icc 0 T, HasDerivAt r
      (-(gridOp (assembled τ sites (fun j => P j t) (fun _=>true)) (r t))) t)
    (small : |ε| *A*(1+‖r 0‖/(lam/4))≤1/2)
    (near : 2*|ε| *A*(1+‖r 0‖/(lam/4))*(1+R)≤1)
    (stable : (N:ℝ)*B*(2*|ε| *A*(1+‖r 0‖/(lam/4))*(1+R))≤lam/4) :
    (∀ t∈Icc 0 T, Coercive (assembled τ sites (fun j => P j t) keep) (lam/4) ∧
      Coercive (assembled τ sites (fun j => P j t) (fun _=>true)) (lam/4)) ∧
    (∫ t in (0:ℝ)..T, ‖r t‖) ≤ ‖r 0‖/(lam/4) := by
  let U := fun t => ∫ u in (0:ℝ)..t, ‖r u‖
  let H := 1+‖r 0‖/(lam/4)
  let D := 2*|ε| *A*H*(1+R)
  let C := fun t => assembled τ sites (fun j => P j t) keep
  let K := fun t => assembled τ sites (fun j => P j t) (fun _=>true)
  have hk : 0<lam/4 := by positivity
  have hH : 0<H := by dsimp [H];positivity
  have hD : 0≤D := by dsimp [D];positivity
  have hr : ContinuousOn r (Icc 0 T) := by simpa only [uIcc_of_le hT] using rac.continuousOn
  have contU : ContinuousOn U (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using
      (intervalIntegral.continuousOn_primitive_interval (show IntegrableOn (fun t => ‖r t‖) (uIcc 0 T) from
        (uIcc_of_le hT ▸ hr.norm : ContinuousOn (fun t => ‖r t‖) (uIcc 0 T)).integrableOn_compact isCompact_uIcc))
  have hr' : ContinuousOn (fun t i => r t i) (Icc 0 T) :=
    continuousOn_pi.mpr fun i => (PiLp.continuous_apply 2 _ i).comp_continuousOn hr
  have mono {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) : U s≤U t :=
    intervalIntegral.integral_mono_interval (le_refl _) hs hst (ae_of_all _ fun _ => norm_nonneg _)
      (clock_integrable (hs.trans hst) (hr.mono (Icc_subset_Icc_right ht)))
  have localGap {t : ℝ} (ht : t∈Icc 0 T) (hu : U t≤H) :
      Coercive (C t) (lam/4) ∧ Coercive (K t) (lam/4) := by
    have co := hr'.mono (Icc_subset_Icc_right ht.2)
    have ic : IntervalIntegrable (fun s => ‖fun i => r s i‖) volume 0 t :=
      (uIcc_of_le ht.1 ▸ co.norm : ContinuousOn (fun s => ‖fun i => r s i‖) (uIcc 0 t)).intervalIntegrable
    have clk : residualArea (fun s i => r s i) t≤H :=
      (intervalIntegral.integral_mono_on ht.1 ic (clock_integrable ht.1 (hr.mono (Icc_subset_Icc_right ht.2)))
        (fun s _ => coordinate_norm_le (r s))).trans hu
    have bound (j : Fin m) (hj : keep j=true) : ‖P j t-P j 0‖≤D := by
      have mov := displacement_of_small_kick (sites j) (fun s i=>r s i) (P j) ht.1 hA co
        (fun s hs => pode j s ⟨hs.1,hs.2.trans ht.2⟩) (hfield j)
        ((mul_le_mul_of_nonneg_left clk (mul_nonneg (abs_nonneg _) hA)).trans small)
        t ⟨ht.1,le_rfl⟩
      apply mov.trans
      dsimp only [D]
      apply mul_le_mul _ (by linarith [initial j hj]) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left clk (by positivity)
    have ep (i j : Fin N) : |C t i j-C 0 i j|≤B*D := by
      apply assembled_move sites _ _ keep hm (mul_nonneg hB hD) _ i j
      intro k kept i' j'
      have b := bound k kept
      have ini := initial k kept
      have pn : ‖P k t‖≤R+1 :=
        (norm_le_norm_sub_add (P k t) (P k 0)).trans (by linarith [show D≤1 from near])
      exact (hlip k i' j' _ _ pn (by linarith)).trans (mul_le_mul_of_nonneg_left b hB)
    have start := coercive_perturb gap (mul_nonneg hB hD) ep
    have endGap : Coercive (C t) (lam/4) := by
      intro v
      apply le_trans _ (start v)
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
      change (N:ℝ)*B*D≤lam/4 at stable
      linarith
    exact ⟨endGap,fun v => (endGap v).trans (assembled_domination htau sites _ keep v)⟩
  have balance {t : ℝ} (ht : t∈Icc 0 T) (hu : U t≤H) :
      U t≤‖r 0‖/(lam/4) := by
    let Aop := fun t => gridOp (K t)
    have flow : CircleSmoothDuhamel.FlowOn Aop (fun _=>0) r (fun _=>0) t := {
      residual_ac := rac.mono (by rw [uIcc_of_le ht.1,uIcc_of_le hT];exact Icc_subset_Icc_right ht.2)
      readout_ac := contDiffOn_const.absolutelyContinuousOnInterval
      ode := ae_of_all _ fun s hs => ⟨rode s ⟨hs.1,hs.2.trans ht.2⟩,by simpa using hasDerivAt_const s (0:ℝ)⟩ }
    apply CircleSmoothDuhamel.area ht.1 hk flow
    intro s hs
    have h := (localGap ⟨hs.1,hs.2.trans ht.2⟩ ((mono hs.1 hs.2 ht.2).trans hu)).2
    exact (coercive_gridOp_iff _ _).1 h (r s)
  have allsmall : U T≤H := by
    by_contra! big
    have start : U 0=0 := by simp [U]
    obtain ⟨t,ht,hit⟩ := intermediate_value_Icc hT contU (show H∈Icc (U 0) (U T) by rw [start];exact ⟨hH.le,big.le⟩)
    have b := balance ht hit.le
    dsimp only [H] at hit
    linarith
  exact ⟨fun t ht => localGap ht ((mono ht.1 ht.2 le_rfl).trans allsmall),balance ⟨hT,le_rfl⟩ allsmall⟩

def both {L : ℕ} {α : Type*} (P M : Fin L → α) : Fin (L+L) → α := Fin.addCases P M

private theorem same_index {L : ℕ} (i : Fin L) : i.addNat L=Fin.natAdd L i :=
  Fin.ext (Nat.add_comm ..)

theorem both_gram {N L : ℕ} {ε : ℝ} (norm : ε^2*(2*(L:ℝ))=1)
    (τ : ℝ) (x : Fin L → Fin N → Site) (P M : Fin L → ℝ → Param) (t : ℝ) :
    gridOp (assembled τ (both x x) (fun j => both P M j t) (fun _=>true)) =
    CircleTangentDrift.gramOp (fun i j => MirrorParity.empirical (ε^2) τ
      (fun k => x k i) (fun k => x k j) P M t) := by
  ext v i
  change (∑ j, assembled τ (both x x) (fun k => both P M k t) (fun _=>true) i j * v j)=
    ∑ j, (MirrorParity.empirical (ε^2) τ (fun k => x k i) (fun k => x k j) P M t/(N:ℝ)) * v j
  apply Finset.sum_congr rfl;intro j _
  simp only [assembled,atom,Fin.sum_univ_add,both,Fin.addCases_left,Fin.addCases_right,
    ↓reduceIte, Nat.cast_add,MirrorParity.empirical,Finset.sum_add_distrib,←Finset.sum_div]
  have den : (L:ℝ)+(L:ℝ)≠0 := by
    intro h
    have z : (2:ℝ)*L=0 := by linarith
    rw [z,mul_zero] at norm
    norm_num at norm
  have e : ε^2=1/((L:ℝ)+L) := (eq_div_iff den).2 (by linarith only [norm])
  rw [e]
  ring

def gridResidual {N L : ℕ} (ε : ℝ) (x : Fin L → Fin N → Site) (y : Fin N → ℝ)
    (P M : Fin L → ℝ → Param) (t : ℝ) : Grid N :=
  WithLp.toLp 2 (residual ε x y (fun j => P j t) (fun j => M j t))

theorem raw_scale {N : ℕ} (hN : 0<N) (v : Fin N → ℝ) :
    sqrt (N:ℝ) • CircleTangentDrift.rmsCoordinates v=WithLp.toLp 2 v := by
  have ps := sqrt_pos.mpr (show 0<(N:ℝ) by exact_mod_cast hN)
  ext i;change sqrt (N:ℝ)*(v i/sqrt (N:ℝ))=v i;field_simp

theorem residual_paired_derivative {N L : ℕ} {τ ε : ℝ} (hN : 0<N)
    (norm : ε^2*(2*(L:ℝ))=1) (x : Fin L → Fin N → Site) (y : Fin N → ℝ)
    (P M : Fin L → ℝ → Param) (t : ℝ)
    (hp : ∀ j, HasDerivAt (P j) (ε • field τ
      (fun i => gridResidual ε x y P M t i) (x j) (P j t)) t)
    (hm : ∀ j, HasDerivAt (M j) (ε • field τ
      (fun i => gridResidual ε x y P M t i) (x j) (M j t)) t) :
    HasDerivAt (gridResidual ε x y P M)
      (-(gridOp (assembled τ (both x x) (fun j => both P M j t) (fun _=>true)) (gridResidual ε x y P M t))) t := by
  let raw := fun s => residual ε x y (fun j=>P j s) (fun j=>M j s)
  have h := (CircleSmoothDuhamel.grid_ode τ ε x y P M hp hm).const_smul (sqrt (N:ℝ))
  change HasDerivAt (fun s => sqrt (N:ℝ) • CircleTangentDrift.rmsCoordinates (raw s))
    (sqrt (N:ℝ) • (-(CircleTangentDrift.gramOp _ (CircleTangentDrift.rmsCoordinates (raw t))))) t at h
  simp_rw [raw_scale hN] at h
  rw [smul_neg,←map_smul,raw_scale hN] at h
  rwa [both_gram norm]

theorem ac_of_velocity {T : ℝ} (hT : 0≤T) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f v : ℝ → V} (hd : ∀ t∈Icc 0 T, HasDerivAt f (v t) t)
    (hc : ContinuousOn v (Icc 0 T)) : AbsolutelyContinuousOnInterval f 0 T := by
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have lip := (convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (C:=Real.nnabs K) (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht =>
    (show ‖v t‖ ≤ |K| from (b t ht).trans (le_abs_self K)))
  rw [←uIcc_of_le hT] at lip
  exact lip.absolutelyContinuousOnInterval

/-- Closed bootstrap for the actual two-branch network. Its residual is
defined from the nonlinear network outputs. Only the per-neuron physical ODE
is required, with its common residual fed back into both branches. -/
theorem network_bootstrap {N L : ℕ} {τ ε T R A B lam : ℝ}
    (hN : 0<N) (hL : 0<L) (norm : ε^2*(2*(L:ℝ))=1)
    (x : Fin L → Fin N → Site) (y : Fin N → ℝ) (P M : Fin L → ℝ → Param)
    (keep : Fin (L+L) → Bool) (hT : 0≤T) (htau : 0≤τ)
    (hR : 0≤R) (hA : 0≤A) (hB : 0≤B) (hlam : 0<lam) :
    let S := both x x
    let paths := both P M
    let r := gridResidual ε x y P M
    let K := fun t => assembled τ S (fun j => paths j t)
    (∀ j, keep j=true → ‖paths j 0‖≤R) →
    Coercive (K 0 keep) (lam/2) →
    (∀ j u p, ‖field τ u (x j) p‖≤A*‖u‖*(1+‖p‖)) →
    (∀ j i k p q, ‖p‖≤R+1 → ‖q‖≤R+1 →
      |atom τ (x j) p i k-atom τ (x j) q i k|≤B*‖p-q‖) →
    (∀ j t, t∈Icc 0 T → HasDerivAt (P j) (ε • field τ (fun i => r t i) (x j) (P j t)) t) →
    (∀ j t, t∈Icc 0 T → HasDerivAt (M j) (ε • field τ (fun i => r t i) (x j) (M j t)) t) →
    |ε| *A*(1+‖r 0‖/(lam/4))≤1/2 →
    2*|ε| *A*(1+‖r 0‖/(lam/4))*(1+R)≤1 →
    (N:ℝ)*B*(2*|ε| *A*(1+‖r 0‖/(lam/4))*(1+R))≤lam/4 →
    (∀ t∈Icc 0 T, Coercive (K t keep) (lam/4) ∧ Coercive (K t (fun _=>true)) (lam/4)) ∧
      (∫ t in (0:ℝ)..T, ‖r t‖)≤‖r 0‖/(lam/4) := by
  intro S paths r K initial gap fieldBound localLipschitz hp hm small near stable
  have dr (t : ℝ) (ht : t∈Icc 0 T) :
      HasDerivAt r (-(gridOp (K t (fun _=>true)) (r t))) t :=
    residual_paired_derivative hN norm x y P M t (fun j=>hp j t ht) (fun j=>hm j t ht)
  have cp (j : Fin (L+L)) : ContinuousOn (paths j) (Icc 0 T) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [paths,both,Fin.addCases_left] using
        (show ContinuousOn (P i) (Icc 0 T) from fun t ht => (hp i t ht).continuousAt.continuousWithinAt)
    · simpa only [paths,both,Fin.addCases_right] using
        (show ContinuousOn (M i) (Icc 0 T) from fun t ht => (hm i t ht).continuousAt.continuousWithinAt)
  have cr : ContinuousOn r (Icc 0 T) := fun t ht => (dr t ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn (fun t => -(gridOp (K t (fun _=>true)) (r t))) (Icc 0 T) := by
    apply ContinuousOn.neg
    change ContinuousOn (fun t => WithLp.toLp 2 (fun i => ∑ j, K t (fun _=>true) i j*r t j)) _
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ)).symm.continuous.comp_continuousOn
    apply continuousOn_pi.mpr;intro i
    apply continuousOn_finsetSum;intro j _
    apply ContinuousOn.mul _ ((PiLp.continuous_apply 2 _ j).comp_continuousOn cr)
    change ContinuousOn (fun t => (∑ k, atom τ (S k) (paths k t) i j)/((L+L:ℕ):ℝ)) _
    apply ContinuousOn.div_const
    apply continuousOn_finsetSum;intro k _
    exact (((kernel_differentiable _ _ _).continuous.div_const _).comp_continuousOn (cp k))
  apply continued_coercivity (by omega) S paths r keep hT htau hR hA hB hlam initial gap _ _ _
    (ac_of_velocity hT dr cv) dr small near stable
  · exact fun j => Fin.addCases (fun i=>by simpa only [S,both,Fin.addCases_left] using fieldBound i)
      (fun i=>by simpa only [S,both,Fin.addCases_right] using fieldBound i) j
  · exact fun j => Fin.addCases (fun i=>by simpa only [S,both,Fin.addCases_left] using localLipschitz i)
      (fun i=>by simpa only [S,both,Fin.addCases_right] using localLipschitz i) j
  · exact fun j => Fin.addCases (fun i=>by simpa only [S,paths,both,Fin.addCases_left] using hp i)
      (fun i=>by simpa only [S,paths,both,Fin.addCases_right] using hm i) j

/-- A single bound on a site's intercept, input coordinates and first
derivative yields width-independent linear growth of the physical field. -/
def siteBounds (K : ℝ) (u : Site) := |u.act 0|≤K ∧ |u.x.1|≤K ∧ |u.x.2|≤K ∧
  ∀ z, |deriv u.act z|≤K

private theorem average_bound {N : ℕ} (hN : 0<N) (f : Fin N → ℝ) {C : ℝ}
    (h : ∀ i, |f i|≤C) : |(∑ i,f i)/(N:ℝ)|≤C := by
  have n : (0:ℝ)<N := by exact_mod_cast hN
  rw [abs_div,abs_of_pos n,div_le_iff₀ n]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp [mul_comm]))

theorem field_growth {N : ℕ} (hN : 0<N) (τ : ℝ) (sites : Fin N → Site) {K : ℝ}
    (hK : 0≤K) (h : ∀ i, siteBounds K (sites i)) (r : Fin N → ℝ) (p : Param) :
    ‖field τ r sites p‖ ≤ (K+2*K^2+|τ| *K^2)*‖r‖*(1+‖p‖) := by
  let B := (K+2*K^2+|τ| *K^2)*‖r‖*(1+‖p‖)
  have ps : |p.1|≤‖p‖ := norm_fst_le p
  have px : |p.2.1|≤‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
  have py : |p.2.2|≤‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
  have rr (i : Fin N) : |r i|≤‖r‖ := norm_le_pi_norm r i
  have va (i : Fin N) : |val (sites i) p.2|≤(K+2*K^2)*(1+‖p‖) := by
    obtain ⟨z,ux,uy,ds⟩ := h i
    let u := sites i
    have lip := lipschitzWith_of_nnnorm_deriv_le (u.smooth.differentiable (by decide))
      (C:=⟨K,hK⟩) (fun z => (show ‖deriv u.act z‖₊≤⟨K,hK⟩ from ds z))
    have dt : |dot p.2 u.x|≤2*K*‖p‖ := by
      unfold dot
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul]
      linarith only [mul_le_mul ux px (abs_nonneg _) hK,mul_le_mul uy py (abs_nonneg _) hK]
    have dif := lip.dist_le_mul (dot p.2 u.x) 0
    simp only [Real.dist_eq,sub_zero] at dif
    change |u.act (dot p.2 u.x)-u.act 0|≤K*|dot p.2 u.x| at dif
    change |u.act 0|≤K at z
    change |u.act (dot p.2 u.x)|≤_
    have d' : |u.act (dot p.2 u.x)|≤ K + K*(2*K*‖p‖) := by
      linarith only [abs_sub_abs_le_abs_sub (u.act (dot p.2 u.x)) (u.act 0),dif,z,mul_le_mul_of_nonneg_left dt hK]
    nlinarith only [d',sq_nonneg K,mul_nonneg hK (norm_nonneg p)]
  have hval := average_bound hN (fun i => r i*val (sites i) p.2) (fun i =>
    mul_le_mul (rr i) (va i) (abs_nonneg _) (norm_nonneg _) |>.trans_eq (by rfl) |>.trans' (abs_mul ..).le)
  have hid (u : Fin N → ℝ) (hu : ∀ i, |u i|≤K) :
      |(-τ/N)*p.1*(∑ i, r i*slope (sites i) p.2*u i)|≤B := by
    have g (i : Fin N) : |r i*slope (sites i) p.2*u i|≤‖r‖*K^2 := by
      rw [abs_mul,abs_mul,pow_two,← mul_assoc]
      exact mul_le_mul (mul_le_mul (rr i) ((h i).2.2.2 _) (abs_nonneg _) (norm_nonneg _)) (hu i)
        (abs_nonneg _) (mul_nonneg (norm_nonneg _) hK)
    have b := average_bound hN _ g
    rw [show (-τ/N)*p.1*(∑ i, r i*slope (sites i) p.2*u i)=
      (-τ)*p.1*((∑ i, r i*slope (sites i) p.2*u i)/(N:ℝ)) by ring,abs_mul,abs_mul,abs_neg]
    have b' := mul_le_mul (mul_le_mul_of_nonneg_left ps (abs_nonneg τ)) b (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (norm_nonneg p))
    dsimp [B]
    exact b'.trans (by
      have a := mul_nonneg (add_nonneg hK (by positivity : 0≤2*K^2)) (mul_nonneg (norm_nonneg r) (by positivity : 0≤1+‖p‖))
      have c := mul_nonneg (mul_nonneg (abs_nonneg τ) (sq_nonneg K)) (norm_nonneg r)
      linarith only [a,c])
  simp only [field,Prod.norm_mk,Real.norm_eq_abs,←neg_div]
  change max |(-1/(N:ℝ))*(∑ i,r i*val (sites i) p.2)| (max _ _)≤B
  apply max_le _ (max_le (hid _ (fun i=>(h i).2.1)) (hid _ (fun i=>(h i).2.2.1)))
  rw [show (-1/(N:ℝ))*(∑ i,r i*val (sites i) p.2)= -((∑ i,r i*val (sites i) p.2)/(N:ℝ)) by ring,abs_neg]
  dsimp [B]
  have c := mul_nonneg (mul_nonneg (abs_nonneg τ) (sq_nonneg K))
    (mul_nonneg (norm_nonneg r) (by positivity : 0≤1+‖p‖))
  exact hval.trans (by linarith only [c])

/-- Smooth sites and globally frozen ReLU masks each form a finite family of
site choices on a fixed grid. The local Lipschitz constant is chosen before
the network width or its seed. -/
theorem finite_site_lipschitz {N : ℕ} {J : Type*} [Fintype J] (τ R : ℝ)
    (sites : J → Fin N → Site) : ∃ B : ℝ, 0≤B ∧ ∀ j i k p q, ‖p‖≤R+1 → ‖q‖≤R+1 →
    |atom τ (sites j) p i k-atom τ (sites j) q i k|≤B*‖p-q‖ := by
  have loc (d : J × Fin N × Fin N) : ∃ b : NNReal, LipschitzOnWith b
      (fun p=>atom τ (sites d.1) p d.2.1 d.2.2) (Metric.closedBall (0:Param) (R+1)) :=
    ((kernel_contDiff_two τ _ _).div_const (N:ℝ)).contDiffOn.exists_lipschitzOnWith
      (by decide) (convex_closedBall _ _) (isCompact_closedBall _ _)
  choose b hb using loc
  let B := ∑ d, (b d : ℝ)
  refine ⟨B,Finset.sum_nonneg (fun d _ => (b d).coe_nonneg),?_⟩
  intro j i k p q hp hq
  have v := (hb (j,i,k)).dist_le_mul p (by simpa [Metric.mem_closedBall] using hp)
    q (by simpa [Metric.mem_closedBall] using hq)
  rw [Real.dist_eq,dist_eq_norm] at v
  exact v.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=fun d => (b d:ℝ)) (fun d _ => (b d).coe_nonneg) (Finset.mem_univ _))
    (norm_nonneg _))

def pairMask {L : ℕ} (w : Fin L → Param) (R : ℕ) : Fin (L+L) → Bool :=
  both (fun j => decide (‖w j‖≤(R:ℝ))) (fun j => decide (‖w j‖≤(R:ℝ)))

/-- At initialization the retained set is the same in the two copies of
each pair. This identifies the complete-network normalization with the
sample normalization in the concentration theorem. -/
theorem matched_initial {N L : ℕ} (r : Bool) (τ ε : ℝ) (y : Fin N → ℝ)
    (A : Entry N → Param → ℝ) (w : Fin L → Param) (R : ℕ)
    (x : Fin L → Fin N → Site) (P M : Fin L → ℝ → Param)
    (p0 : ∀ j, P j 0=w j) (m0 : ∀ j, M j 0=reflect (w j))
    (atom_eq : ∀ j i k, atom τ (x j) (w j) i k = A (r,i,k) (w j)) :
    (∀ j, pairMask w R j=true → ‖both P M j 0‖≤(R:ℝ)) ∧
    assembled τ (both x x) (fun j => both P M j 0) (pairMask w R)=
      CircleFiniteWidth.SmoothCoercivity.empirical (fun p : Param=>‖p‖) R A w r ∧
    gridResidual ε x y P M 0=WithLp.toLp 2 (fun i=> -y i) := by
  have nr (p : Param) : ‖reflect p‖=‖p‖ := by simp [reflect_apply,Prod.norm_def]
  refine ⟨?_,?_,?_⟩
  · intro j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · simp only [pairMask,both,Fin.addCases_left,decide_eq_true_eq,p0,imp_self]
    · simp only [pairMask,both,Fin.addCases_right,decide_eq_true_eq,m0,nr,imp_self]
  · funext i k
    simp only [assembled,Fin.sum_univ_add,pairMask,both,Fin.addCases_left,Fin.addCases_right,
      decide_eq_true_eq,p0,m0,Nat.cast_add]
    have eq (j : Fin L) : atom τ (x j) (reflect (w j)) i k=atom τ (x j) (w j) i k := by
      simp only [atom,kernel_reflect]
    simp_rw [eq,atom_eq]
    unfold CircleFiniteWidth.SmoothCoercivity.empirical SmoothCoercivity.average retained
    simp only [indicator,mem_ofPred_eq,←two_mul]
    ring
  · ext i
    change ε*(∑ j, ((P j 0).1*val (x j i) (P j 0).2+(M j 0).1*val (x j i) (M j 0).2))-y i= -y i
    simp [p0,m0]

/-- The width cutoff is deterministic because the initial mirrored residual
is the target and the retained radius is fixed by the population law. -/
theorem eventually_small {N : ℕ} (A B R D lam : ℝ) :
    ∀ᶠ L : ℕ in atTop, let e := 1/sqrt (2*(L:ℝ))
      |e| *A*(1+D/(lam/4))≤1/2 ∧
      2*|e| *A*(1+D/(lam/4))*(1+R)≤1 ∧
      (0<lam → (N:ℝ)*B*(2*|e| *A*(1+D/(lam/4))*(1+R))≤lam/4) := by
  have hinfty : Tendsto (fun L : ℕ => (2:ℝ)*(L:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num)).2 tendsto_natCast_atTop_atTop
  have he : Tendsto (fun L : ℕ => |1/sqrt (2*(L:ℝ))|) atTop (𝓝 0) := by
    simpa only [one_div,abs_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hinfty)).abs
  have h1 := (he.mul_const A).mul_const (1+D/(lam/4))
  have h2 := ((((he.const_mul 2).mul_const A).mul_const (1+D/(lam/4))).mul_const (1+R))
  have H1 : ∀ᶠ L : ℕ in atTop, |1/sqrt (2*(L:ℝ))| *A*(1+D/(lam/4))≤1/2 :=
    h1.eventually_le_const (by norm_num)
  have H2 : ∀ᶠ L : ℕ in atTop, 2*|1/sqrt (2*(L:ℝ))| *A*(1+D/(lam/4))*(1+R)≤1 :=
    h2.eventually_le_const (by norm_num)
  by_cases hl : 0<lam
  · have h3 := h2.const_mul ((N:ℝ)*B)
    have H3 := h3.eventually_le_const (show (N:ℝ)*B*(2*0*A*(1+D/(lam/4))*(1+R))<lam/4 by simpa using hl)
    filter_upwards [H1,H2,H3] with L a b c using ⟨a,b,fun _=>c⟩
  · filter_upwards [H1,H2] with L a b using ⟨a,b,fun p=>False.elim (hl p)⟩

/-- Pathwise conclusion used by the static and moving-kernel comparison.
Both rate copies use the same Gaussian event and can be observed at any T. -/
def TrainsOn {N L : ℕ} (R : ℕ) (rates : Bool → ℝ) (x : Fin L → Fin N → Site)
    (y : Fin N → ℝ) (lam : ℝ) (w : Fin L → Param) := ∀ r : Bool, ∀ T≥0,
    ∀ P M : Fin L → ℝ → Param, (∀ j, P j 0=w j) → (∀ j, M j 0=reflect (w j)) →
    let e := 1/sqrt (2*(L:ℝ))
    let u := gridResidual e x y P M
    (∀ j t, t∈Icc 0 T → HasDerivAt (P j) (e • field (rates r) (fun i=>u t i) (x j) (P j t)) t) →
    (∀ j t, t∈Icc 0 T → HasDerivAt (M j) (e • field (rates r) (fun i=>u t i) (x j) (M j t)) t) →
    (∀ t∈Icc 0 T, Coercive (assembled (rates r) (both x x) (fun j=>both P M j t) (pairMask w R)) (lam/4) ∧
      ∀ v, (lam/4)*‖v‖^2≤ inner ℝ v (CircleTangentDrift.gramOp (fun i k => MirrorParity.empirical (e^2)
        (rates r) (fun j=>x j i) (fun j=>x j k) P M t) v)) ∧
    (∫ t in (0:ℝ)..T, ‖u t‖)≤‖WithLp.toLp 2 (fun i=> -y i)‖/(lam/4)

abbrev Typical {N : ℕ} (rates : Bool → ℝ) (site : Param → Fin N → Site) (y : Fin N → ℝ) (lam : ℝ) :=
  ∃ R : ℕ, ∃ c : ℝ, 0<c ∧ ∀ᶠ L : ℕ in atTop, ∃ G : Set (Fin L → Param),
    MeasurableSet G ∧ (samples gaussianParam L).real Gᶜ≤2*(Fintype.card (Entry N):ℝ)*exp (-c*(L:ℝ)) ∧
    ∀ w∈G, TrainsOn R rates (fun j => site (w j)) y lam w

/-- A finite collection of possible physical site profiles suffices. This
covers a common smooth grid and the finitely many masks of a frozen grid. -/
theorem typical_of_initial {N : ℕ} {J : Type*} [Fintype J] (hN : 0<N) {lam K : ℝ}
    (hl : 0<lam) (hk : 0≤K) (rates : Bool → ℝ) (hr : ∀ r, 0≤rates r) (y : Fin N → ℝ)
    (s : J → Fin N → Site) (select : Param → J) (hs : ∀ j i, siteBounds K (s j i))
    (A : Entry N → Param → ℝ)
    (matchAtom : ∀ r p i k, atom (rates r) (s (select p)) p i k=A (r,i,k) p)
    (start : ∃ R : ℕ, ∃ c : ℝ, 0<c ∧ ∀ L : ℕ, 0<L → ∃ G : Set (Fin L → Param),
      MeasurableSet G ∧ (samples gaussianParam L).real Gᶜ≤2*(Fintype.card (Entry N):ℝ)*exp (-c*(L:ℝ)) ∧
      ∀ w∈G, ∀ r, Coercive (CircleFiniteWidth.SmoothCoercivity.empirical (fun p : Param=>‖p‖) R A w r) (lam/2)) :
    Typical rates (fun p => s (select p)) y lam := by
  obtain ⟨R,c,hc,good⟩ := start
  choose B hB lip using fun r => finite_site_lipschitz (rates r) (R:ℝ) s
  let a := fun r => K+2*K^2+|rates r| *K^2
  let D := ‖WithLp.toLp 2 (fun i=> -y i)‖
  have ha (r) : 0≤a r := by dsimp [a];positivity
  have lim := Filter.eventually_all.mpr (fun r => eventually_small (N:=N) (a r) (B r) (R:ℝ) D lam)
  refine ⟨R,c,hc,?_⟩
  filter_upwards [eventually_ge_atTop 1,lim] with L hL small
  obtain ⟨G,mg,bg,gap⟩ := good L hL
  refine ⟨G,mg,bg,?_⟩
  intro w hw r T hT P M p0 m0 e u hp hm
  let x := fun j => s (select (w j))
  have e2 : e^2*(2*(L:ℝ))=1 := by
    have pl : (0:ℝ)<L := by exact_mod_cast hL
    have pn : 0 < (2:ℝ)*L := by positivity
    dsimp [e];rw [div_pow,sq_sqrt pn.le];field_simp
  obtain ⟨ini,mat,ru⟩ := matched_initial r (rates r) e y A w R x P M p0 m0
    (fun j i k => matchAtom r (w j) i k)
  have d : ‖u 0‖=D := congrArg (‖·‖) ru
  obtain ⟨lo,near,step⟩ := small r
  rw [←d] at lo near step
  have boot := network_bootstrap hN hL e2 x y P M (pairMask w R) hT (hr r) (by positivity) (ha r) (hB r) hl
    ini (show Coercive (assembled (rates r) (both x x) (fun j=>both P M j 0) (pairMask w R)) (lam/2) by
      rw [mat];exact gap w hw r) (fun j v p=>field_growth hN (rates r) (x j) hk (hs _) v p)
    (fun j=>lip r (select (w j))) hp hm lo near (step hl)
  refine ⟨fun t ht => ⟨(boot.1 t ht).1,?_⟩,by simpa only [←ru] using boot.2⟩
  rw [←both_gram e2]
  exact (coercive_gridOp_iff _ _).1 (boot.1 t ht).2

/-- Every smooth mirrored trajectory from the high-probability Gaussian
event retains its training gap at both rates, uniformly over its horizon. -/
theorem smooth_typical {N : ℕ} (hN : 0<N) (rates : Bool → ℝ) (hr : ∀ r, 0≤rates r)
    (s : Fin N → Site) (y : Fin N → ℝ) {K lam : ℝ} (hK : 0≤K) (hl : 0<lam)
    (hs : ∀ i, siteBounds K (s i))
    (gap : ∀ r, Coercive (population gaussianParam (gridAtom rates s) r) lam) :
    Typical rates (fun _ => s) y lam := by
  have ds (i : Fin N) : ∃ B : NNReal, ∀ z, ‖deriv (s i).act z‖₊≤B :=
    ⟨⟨K,hK⟩,(hs i).2.2.2⟩
  obtain ⟨R,_,c,hc,good⟩ := smooth_gaussian_event hN rates s ds hl gap
  exact typical_of_initial hN hl hK rates hr y (fun _ : Unit => s) (fun _=>()) (fun _ =>hs)
    (gridAtom rates s) (fun _ _ _ _=>rfl) ⟨R,c,hc,good⟩

/-- The same event and closed bootstrap for the initial, sample-dependent
binary masks used throughout globally frozen ReLU training. -/
theorem frozen_typical {N : ℕ} (hN : 0<N) (rates : Bool → ℝ) (hr : ∀ r, 0≤rates r)
    (x : Fin N → Plane) (hx : ∀ i, |(x i).1|≤1 ∧ |(x i).2|≤1) (y : Fin N → ℝ)
    {lam : ℝ} (hl : 0<lam)
    (gap : ∀ r, Coercive (population gaussianParam (frozenAtom rates x) r) lam) :
    Typical rates (fun p i => globalFrozen p.2 (x i)) y lam := by
  let s := fun (b : Fin N → Bool) i => frozenSite (if b i then 1 else 0) (x i)
  let choose := fun (p : Param) i => decide (0<dot p.2 (x i))
  have hs (j : Fin N → Bool) (i : Fin N) : siteBounds 1 (s j i) := by
    unfold siteBounds s
    cases j i <;> simp [frozenSite,(hx i).1,(hx i).2]
  have eq (p : Param) (i : Fin N) : s (choose p) i=globalFrozen p.2 (x i) := by simp [s,choose,globalFrozen]
  have eqs : (fun p => s (choose p))=(fun (p : Param) i => globalFrozen p.2 (x i)) := funext fun p => funext (eq p)
  obtain ⟨R,_,c,hc,good⟩ := frozen_gaussian_event hN rates x hl gap
  rw [←eqs]
  apply typical_of_initial hN hl (by norm_num : (0:ℝ)≤1) rates hr y s choose hs (frozenAtom rates x) _ ⟨R,c,hc,good⟩
  intro r p i k
  simp only [atom,eq,frozenAtom,gate,globalFrozen]

end CircleFiniteWidth.SmoothBootstrap
