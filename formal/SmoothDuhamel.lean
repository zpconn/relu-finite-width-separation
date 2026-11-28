module
public import CircleSharpTracking
public import MirrorParity
import all CircleSharpTracking
import all CircleFlowTracking
import all CircleTangentDrift
import all MirrorParity
import Mathlib.Tactic

/-! Time-dependent smooth/frozen empirical kernels on coercive trajectories.
The grid norm can be the Euclidean norm of the RMS-normalized residual.
We use the physical sign convention r=f-y, hence Y'=-q r. -/
public section
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace CircleSmoothDuhamel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The actual residual and scalar readout obey the moving grid and row ODEs. -/
structure FlowOn (A : ℝ → V →L[ℝ] V) (q : ℝ → V →L[ℝ] ℝ)
    (r : ℝ → V) (Y : ℝ → ℝ) (T : ℝ) : Prop where
  residual_ac : AbsolutelyContinuousOnInterval r 0 T
  readout_ac : AbsolutelyContinuousOnInterval Y 0 T
  ode : ∀ᵐ t : ℝ, t ∈ Icc 0 T →
    HasDerivAt r (-A t (r t)) t ∧ HasDerivAt Y (-q t (r t)) t

variable {A : ℝ → V →L[ℝ] V} {q : ℝ → V →L[ℝ] ℝ} {r : ℝ → V} {Y : ℝ → ℝ}

/-- Positive coercivity only along the moving residual pays its entire integrated length. -/
theorem area {T k : ℝ} (hT : 0≤T) (hk : 0<k) (h : FlowOn A q r Y T)
    (gap : ∀ t ∈ Icc 0 T, k*‖r t‖^2≤ inner ℝ (r t) (A t (r t))) :
    (∫ t in (0:ℝ)..T, ‖r t‖) ≤ ‖r 0‖/k := by
  have ab := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval h.residual_ac
  have e := CircleSharpTracking.integrated_response r (fun _ => 0) (k:=k) hT ab
    intervalIntegrable_const (by
      filter_upwards [h.ode] with t ht hm
      exact ⟨le_rfl,_,(ht hm).1,by rw [inner_neg_right,mul_zero,add_zero];linarith [gap t hm]⟩)
  simp only [intervalIntegral.integral_zero,add_zero] at e
  apply (le_div_iff₀ hk).2
  linarith [norm_nonneg (r T)]

theorem residual_decay {T k : ℝ} (hT : 0≤T) (h : FlowOn A q r Y T)
    (gap : ∀ t ∈ Icc 0 T, k*‖r t‖^2≤ inner ℝ (r t) (A t (r t))) :
    ‖r T‖ ≤ exp (-(k*T))*‖r 0‖ := by
  have ab := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval h.residual_ac
  apply CircleFlowTracking.residual_decay (A:=A) hT (by simpa only [Pi.mul_def,Function.comp_def,pow_two] using ab.mul ab)
  filter_upwards [h.ode] with t ht hm
  exact ⟨(ht hm).1,gap t hm⟩

/-- Perturb the empirical frozen evolution with the actual kernel at each instant. -/
theorem residual_comparison {T k lam e : ℝ} (hT : 0≤T) (hk : 0<k) (he : 0≤e)
    (h : FlowOn A q r Y T) (K : V →L[ℝ] V) (f : ℝ → V)
    (af : AbsolutelyContinuousOnInterval f 0 T) (start : r 0=f 0)
    (df : ∀ t ∈ Icc 0 T, HasDerivAt f (-K (f t)) t)
    (gap : ∀ t ∈ Icc 0 T, k*‖r t‖^2≤ inner ℝ (r t) (A t (r t)))
    (refgap : ∀ v, lam*‖v‖^2≤ inner ℝ v (K v)) (move : ∀ t ∈ Icc 0 T, ‖K-A t‖≤e) :
    ‖r T-f T‖+lam*(∫ t in (0:ℝ)..T, ‖r t-f t‖) ≤ e*(‖r 0‖/k) := by
  apply le_trans (CircleSharpTracking.frozen_error_balance r f K hT he
    (lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (h.residual_ac.fun_sub af))
    h.residual_ac.continuousOn.norm.intervalIntegrable start refgap ?_)
    (mul_le_mul_of_nonneg_left (area hT hk h gap) he)
  filter_upwards [h.ode] with t ht hm
  exact ⟨A t,(ht hm).1,df t hm, move t hm⟩

/-- Exactly subtract the empirical interpolating row evaluated at the current residual.
The remaining time derivative only contains moving-row and moving-Gram differences. -/
theorem projection_error {T k e d : ℝ} (hT : 0≤T) (hk : 0<k) (he : 0≤e) (hd : 0≤d)
    (h : FlowOn A q r Y T) (K : V →L[ℝ] V) (p : V →L[ℝ] ℝ)
    (gap : ∀ t ∈ Icc 0 T, k*‖r t‖^2≤ inner ℝ (r t) (A t (r t)))
    (move : ∀ t ∈ Icc 0 T, ‖K-A t‖≤e)
    (row : ∀ t ∈ Icc 0 T, ‖q t-p.comp K‖≤d) :
    |(Y T-p (r T))-(Y 0-p (r 0))|≤(d+‖p‖*e)*(‖r 0‖/k) := by
  have ac := h.readout_ac.fun_sub (p.lipschitzWith.comp_absolutelyContinuousOnInterval h.residual_ac)
  have step := CircleSharpTracking.endpoint_variation (C:=d+‖p‖*e) hT ac
    h.residual_ac.continuousOn.norm.intervalIntegrable (by
      filter_upwards [h.ode] with t ht hi
      have hm : t∈Icc 0 T := ⟨hi.1.le,hi.2⟩
      obtain ⟨dr,dy⟩ := ht hm
      have hrow : ‖q t-p.comp (A t)‖ ≤ d+‖p‖*e := by
        calc
          _ ≤ ‖q t-p.comp K‖+‖p.comp K-p.comp (A t)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖q t-p.comp K‖+‖p.comp (K-A t)‖ := by rw [ContinuousLinearMap.comp_sub]
          _ ≤ _ := add_le_add (row t hm) ((p.opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left (move t hm) (norm_nonneg _)))
      rw [show deriv (fun i => Y i-(p ∘ r) i) t = _ from (dy.sub (p.hasFDerivAt.comp_hasDerivAt t dr)).deriv,map_neg]
      have eq : -q t (r t)- -p (A t (r t)) = -((q t-p.comp (A t)) (r t)) := by simp;ring
      rw [eq,abs_neg,←Real.norm_eq_abs]
      exact ((q t-p.comp (A t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hrow (norm_nonneg _)))
  exact step.trans (mul_le_mul_of_nonneg_left (area hT hk h gap) (add_nonneg hd (mul_nonneg (norm_nonneg _) he)))

/-- Uniform same-time Duhamel error, in particular O(1/m) at drift radii of that order.
The frozen baseline retains its full transient. -/
theorem readout_comparison {T k lam e d : ℝ} (hT : 0≤T) (hk : 0<k) (hlam : 0≤lam)
    (he : 0≤e) (hd : 0≤d) (h : FlowOn A q r Y T)
    (K : V →L[ℝ] V) (p : V →L[ℝ] ℝ) (f : ℝ → V) (af : AbsolutelyContinuousOnInterval f 0 T)
    (start : r 0=f 0) (df : ∀ t ∈ Icc 0 T, HasDerivAt f (-K (f t)) t)
    (gap : ∀ t ∈ Icc 0 T, k*‖r t‖^2≤ inner ℝ (r t) (A t (r t)))
    (refgap : ∀ v, lam*‖v‖^2≤ inner ℝ v (K v)) (move : ∀ t ∈ Icc 0 T, ‖K-A t‖≤e)
    (row : ∀ t ∈ Icc 0 T, ‖q t-p.comp K‖≤d) :
    |Y T-(Y 0-p (r 0)+p (f T))| ≤ (d+2*‖p‖*e)*(‖r 0‖/k) := by
  have projected := projection_error hT hk he hd h K p gap move row
  have bal := residual_comparison hT hk he h K f af start df gap refgap move
  have non : 0≤∫ t in (0:ℝ)..T, ‖r t-f t‖ := intervalIntegral.integral_nonneg hT (fun t _ => norm_nonneg _)
  have err : ‖r T-f T‖≤e*(‖r 0‖/k) := by linarith [mul_nonneg hlam non]
  have obs := (p.le_opNorm (r T-f T)).trans (mul_le_mul_of_nonneg_left err (norm_nonneg p))
  rw [Real.norm_eq_abs] at obs
  rw [show Y T-(Y 0-p (r 0)+p (f T))=((Y T-p (r T))-(Y 0-p (r 0)))+p (r T-f T) by rw [map_sub];ring]
  exact (abs_add_le _ _).trans ((add_le_add projected obs).trans_eq (by ring))

/-- Terminal circle readout, constructed from the true scalar velocity. -/
@[expose] def terminal (Y : ℝ → ℝ) := Y 0+∫ t in Ioi (0:ℝ), deriv Y t

/-- On the coercive event the signed residual vanishes, the true output has a
limit, and the limit differs from the initial empirical kernel interpolant by
at most the integrated row and Gram movement. -/
theorem terminal_comparison {k e d : ℝ} (hk : 0<k) (he : 0≤e) (hd : 0≤d)
    (h : ∀ T≥0, FlowOn A q r Y T) (K : V →L[ℝ] V) (p : V →L[ℝ] ℝ)
    (gap : ∀ t≥0, k*‖r t‖^2 ≤ inner ℝ (r t) (A t (r t)))
    (move : ∀ t≥0, ‖K-A t‖≤e) (row : ∀ t≥0, ‖q t-p.comp K‖≤d) :
    Tendsto r atTop (𝓝 0) ∧ IntegrableOn (deriv Y) (Ioi (0:ℝ)) ∧
    Tendsto Y atTop (𝓝 (terminal Y)) ∧
    |terminal Y-(Y 0-p (r 0))| ≤ (d+‖p‖*e)*(‖r 0‖/k) := by
  have decay (t : ℝ) (ht : 0≤t) : ‖r t‖ ≤ exp (-(k*t))*‖r 0‖ :=
    residual_decay ht (h t ht) (fun u hu => gap u hu.1)
  have et : Tendsto (fun t : ℝ => exp (-(k*t))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk))
  have rz : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => decay t ht)
    simpa using et.mul_const ‖r 0‖
  let M := d+‖p.comp K‖
  have cap (t : ℝ) (ht : 0≤t) : ‖q t‖≤M :=
    (norm_le_norm_sub_add (q t) (p.comp K)).trans (add_le_add (row t ht) le_rfl)
  have hp : 0≤M := add_nonneg hd (norm_nonneg _)
  have ode_nat : ∀ᵐ t : ℝ, ∀ n : ℕ, t∈Icc 0 (n:ℝ) → HasDerivAt Y (-q t (r t)) t := by
    apply ae_all_iff.2
    intro n
    filter_upwards [(h n (Nat.cast_nonneg n)).ode] with t ht hs using (ht hs).2
  have iy : IntegrableOn (deriv Y) (Ioi (0:ℝ)) := by
    have ex := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0).const_mul (M*‖r 0‖)
    apply ex.mono' (measurable_deriv Y).aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [ode_nat] with t ode ht
    obtain ⟨n,hn⟩ := exists_nat_ge t
    rw [(ode n ⟨le_of_lt ht,hn⟩).deriv,norm_neg]
    have hi := ((q t).le_opNorm _).trans (mul_le_mul (cap t (le_of_lt ht)) (decay t (le_of_lt ht))
      (norm_nonneg _) hp)
    simpa only [neg_mul,Pi.mul_apply] using hi.trans_eq (show M*(exp (-(k*t))*‖r 0‖) =
      (M*‖r 0‖)*exp (-k*t) by rw [neg_mul];ring)
  have lim := (intervalIntegral_tendsto_integral_Ioi (0:ℝ) iy tendsto_id).const_add (Y 0)
  have yl : Tendsto Y atTop (𝓝 (terminal Y)) := lim.congr' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [id_eq,(h t ht).readout_ac.integral_deriv_eq_sub]
    ring)
  refine ⟨rz,iy,yl,?_⟩
  have pr := (p.continuous.tendsto 0).comp rz
  have hlim := (((yl.sub pr).sub_const (Y 0-p (r 0))).abs)
  rw [map_zero,sub_zero] at hlim
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using
    projection_error ht hk he hd (h t ht) K p (fun u hu => gap u hu.1)
      (fun u hu => move u hu.1) (fun u hu => row u hu.1)

open MirrorParity CircleTangentDrift

/-- Network value for arbitrary neuron-dependent fixed sites, including a globally
frozen mask, with the two branches retaining separate nonlinear parameter paths. -/
@[expose] def output {L : ℕ} (ε : ℝ) (u : Fin L → Site)
    (P M : Fin L → ℝ → Param) (t : ℝ) :=
  ε*∑ j, ((P j t).1*val (u j) (P j t).2+(M j t).1*val (u j) (M j t).2)

private theorem atom_ode {N : ℕ} (τ ε : ℝ) (u : Site) (x : Fin N → Site)
    (r : Fin N → ℝ) {p : ℝ → Param} {t : ℝ}
    (hp : HasDerivAt p (ε • field τ r x (p t)) t) :
    HasDerivAt (fun s => (p s).1*val u (p s).2)
      ((-ε/N)*∑ i, kernel τ u (x i) (p t)*r i) t := by
  let d := ε • field τ r x (p t)
  have a := (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt t hp
  have w := (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt t hp
  have b := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t w
  have c := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t w
  change HasDerivAt (fun s => (p s).1) d.1 t at a
  change HasDerivAt (fun s => (p s).2.1) d.2.1 t at b
  change HasDerivAt (fun s => (p s).2.2) d.2.2 t at c
  apply (neuron_output_derivative u a b c).congr_deriv
  dsimp [d,field,kernel,MirrorParity.dot]
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The pointwise query ODE has its empirical mixed Jacobian row divided by N. -/
theorem output_ode {N L : ℕ} (τ ε : ℝ) (u : Fin L → Site) (x : Fin L → Fin N → Site)
    (r : Fin N → ℝ) (P M : Fin L → ℝ → Param) {t : ℝ}
    (hp : ∀ j, HasDerivAt (P j) (ε • field τ r (x j) (P j t)) t)
    (hm : ∀ j, HasDerivAt (M j) (ε • field τ r (x j) (M j t)) t) :
    HasDerivAt (output ε u P M) (-rowOp (fun i => empirical (ε^2) τ u (fun j => x j i) P M t)
      (rmsCoordinates r)) t := by
  have h := (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
      (atom_ode τ ε (u j) (x j) r (hp j)).add (atom_ode τ ε (u j) (x j) r (hm j)))).const_mul ε
  apply h.congr_deriv
  rw [rowOp_rms]
  simp only [empirical,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin N)) (t:=Finset.univ (α:=Fin L))]
  simp only [Finset.sum_div, ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Both moving training kernels in RMS-isometric grid coordinates follow from
the nonlinear parameter velocities with their actual residual. -/
theorem grid_ode {N L : ℕ} (τ ε : ℝ) (x : Fin L → Fin N → Site) (y : Fin N → ℝ)
    (P M : Fin L → ℝ → Param) {t : ℝ} :
    let r := fun s => residual ε x y (fun j => P j s) (fun j => M j s)
    (∀ j, HasDerivAt (P j) (ε • field τ (r t) (x j) (P j t)) t) →
    (∀ j, HasDerivAt (M j) (ε • field τ (r t) (x j) (M j t)) t) →
    HasDerivAt (fun s => rmsCoordinates (r s))
      (-gramOp (fun i k => empirical (ε^2) τ (fun j => x j i) (fun j => x j k) P M t)
        (rmsCoordinates (r t))) t := by
  intro r hp hm
  let K : Matrix (Fin N) (Fin N) ℝ := fun i k => empirical (ε^2) τ (fun j => x j i) (fun j => x j k) P M t
  let v := fun i => -rowOp (K i) (rmsCoordinates (r t))
  have dr (i : Fin N) : HasDerivAt (fun s => r s i) (v i) t :=
    (output_ode τ ε (fun j => x j i) x (r t) P M hp hm).sub_const (y i)
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ)).symm
  have h : HasDerivAt (fun s i => r s i/sqrt N) (fun i => v i/sqrt N) t :=
    hasDerivAt_pi.mpr (fun i => (dr i).div_const _)
  apply (E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h).congr_deriv
  ext i
  change v i/sqrt N = -(gramOp K (rmsCoordinates (r t)) i)
  dsimp only [v]
  rw [rowOp_rms,gramOp_apply]
  simp only [rmsCoordinates,WithLp.ofLp_toLp,←mul_div_assoc,←Finset.sum_div]
  ring

/-- The uniformly normalized population circle readout of the network. -/
@[expose] def angularOutput {L : ℕ} (ε : ℝ) (u : ℝ → Fin L → Site)
    (P M : Fin L → ℝ → Param) (t : ℝ) :=
  (1/(2*π))*∫ θ, output ε (u θ) P M t ∂angles

/-- Integrate the physical query ODE before identifying the empirical circle row.
The local domination assumptions only justify differentiating the angular integral. -/
theorem angular_output_ode {N L : ℕ} (τ ε : ℝ) (u : ℝ → Fin L → Site) (x : Fin L → Fin N → Site)
    (r : Fin N → ℝ) (P M : Fin L → ℝ → Param) {t : ℝ}
    (hp : ∀ j, HasDerivAt (P j) (ε • field τ r (x j) (P j t)) t)
    (hm : ∀ j, HasDerivAt (M j) (ε • field τ r (x j) (M j t)) t)
    {U : Set ℝ} {B : ℝ → ℝ} (hU : U∈𝓝 t)
    (meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun θ => output ε (u θ) P M s) angles)
    (initial : Integrable (fun θ => output ε (u θ) P M t) angles)
    (lip : ∀ᵐ θ ∂angles, LipschitzOnWith (Real.nnabs (B θ)) (output ε (u θ) P M) U)
    (dom : Integrable B angles)
    (kernel_int : ∀ i, Integrable (fun θ => empirical (ε^2) τ (u θ) (fun j => x j i) P M t) angles) :
    HasDerivAt (angularOutput ε u P M)
      (-rowOp (fun i => circleRow (ε^2) τ u (fun j => x j i) P M t) (rmsCoordinates r)) t := by
  let kernelAt := fun θ i => empirical (ε^2) τ (u θ) (fun j => x j i) P M t
  let vel := fun θ => -rowOp (kernelAt θ) (rmsCoordinates r)
  have dv : ∀ᵐ θ ∂angles, HasDerivAt (output ε (u θ) P M) (vel θ) t :=
    ae_of_all _ (fun θ => output_ode τ ε (u θ) x r P M hp hm)
  have velform : vel = fun θ => -(∑ i, kernelAt θ i*r i)/(N:ℝ) := by
    funext θ;unfold vel;rw [rowOp_rms];ring
  have ink (i : Fin N) : Integrable (fun θ => kernelAt θ i*r i) angles := (kernel_int i).mul_const _
  have sm : Integrable (fun θ => ∑ i, kernelAt θ i*r i) angles := integrable_finsetSum _ (fun i _ => ink i)
  have mv : Integrable vel angles := by rw [velform];exact sm.neg.div_const _
  obtain ⟨_,der⟩ := hasDerivAt_integral_of_dominated_loc_of_lip hU meas initial
    mv.aestronglyMeasurable lip dom dv
  apply (der.const_mul (1/(2*π))).congr_deriv
  rw [velform,rowOp_rms]
  simp only [circleRow,integral_div,integral_neg,integral_finsetSum _ (fun i _ => ink i),
    integral_mul_const,mul_assoc,←Finset.mul_sum,kernelAt]
  ring

end CircleSmoothDuhamel
