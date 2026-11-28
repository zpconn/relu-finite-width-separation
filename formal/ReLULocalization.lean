module
public import CircleSharpTracking
public import SmoothStaticTaylor
import all CircleActualTracking
import all CircleSharpTracking
import all CircleTangentDrift
import all CircleFlowPath
import all CircleFlowTracking
import Mathlib.Tactic

/-! Localization of physical finite-width ReLU flows. The residual sign is
prediction minus target. All grid norms and operators use RMS coordinates.
The estimates hold pathwise for every compatible Clarke gate selection. -/
@[expose] public section
noncomputable section
namespace CircleFiniteWidth.ReLULocalization
open Real MeasureTheory Set Filter CircleFlowPath CircleTangentDrift
variable {N m : ℕ} {y : Fin N → ℝ}

abbrev Grid (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev Op (N : ℕ) := Grid N →L[ℝ] Grid N

def gridR (y : Fin N → ℝ) (z : State m) : Grid N :=
  rmsCoordinates (residual (circleInput N) y (1/sqrt m) z)

def initialOp (τ : ℝ) (z : State m) : Op N :=
  gramOp (gridGram τ z (startGates z))

/-- Training-grid motion needs one marked energy per node. No estimate of
the angular-row motion enters the coercivity bootstrap. -/
theorem gram_motion {τ ρ : ℝ} {z₀ z : State m} {g : Fin N → Fin m → ℝ}
    (hn : 0 < N) (hm : 0 < m) (hτ : |τ|≤2) (hρ : 0≤ρ) (small : ρ≤1)
    (energy : meanEnergy z₀≤4)
    (margin : ∀ i : Fin N, marginMass z₀ ρ (circleInput N i)≤16*ρ)
    (tube : Tube ρ z₀ z) (ad : gridGates z g) :
    ‖gramOp (gridGram τ z g)-initialOp (N:=N) τ z₀‖ ≤ 112*ρ := by
  rw [initialOp, ← gramOp_sub]
  apply gramOp_norm hn (by positivity)
  intro i j
  apply (entry_drift hm (by norm_num : (1:ℝ)≤2) hτ hρ (grid_unit i) (grid_unit j)
    tube tube (ad i) (ad j) (startGates_admissible z₀ i) (startGates_admissible z₀ j)).trans
  have h := mul_le_mul_of_nonneg_left energy (by positivity : 0≤4*ρ+2*ρ^2)
  nlinarith [margin i, margin j, mul_nonneg hρ (sub_nonneg.mpr small)]

theorem grid_ode {z : ℝ → State m} {τ T : ℝ}
    (F : IsFlow (circleInput N) y (1/sqrt m) τ T z) :
    ∀ᵐ t : ℝ, t ∈ uIcc 0 T → ∃ g : Fin N → Fin m → ℝ, gridGates (z t) g ∧
      HasDerivAt (fun s => gridR y (z s)) (-(gramOp (gridGram τ (z t) g) (gridR y (z t)))) t := by
  filter_upwards [ae_residual_eq F] with t ht hmem
  obtain ⟨g,ad,hvel,der⟩ := ht hmem
  refine ⟨g,ad,?_⟩
  have each (i : Fin N) := der i
  simp_rw [hvel,velocity_contraction] at each
  apply (CircleTangentDrift.rms_deriv each).congr_deriv
  ext i
  rw [PiLp.neg_apply, gramOp_apply]
  change (-(∑ j, _ * _)/N)/sqrt N = -((∑ j, _ * (_/sqrt N))/N)
  simp only [gridGram, ← mul_div_assoc, ← Finset.sum_div]
  ring

theorem grid_ac {z : ℝ → State m} {τ T : ℝ}
    (F : IsFlow (circleInput N) y (1/sqrt m) τ T z) :
    AbsolutelyContinuousOnInterval (fun s => gridR y (z s)) 0 T := by
  let r (s : ℝ) := residual (circleInput N) y (1/sqrt m) (z s)
  let term (i : Fin N) (s : ℝ) : Grid N := PiLp.single 2 i (r s i / sqrt N)
  have each (i : Fin N) : AbsolutelyContinuousOnInterval (term i) 0 T := by
    have iso : Isometry (fun a : ℝ => (PiLp.single 2 i a : Grid N)) :=
      Isometry.of_dist_eq (fun _ _ => PiLp.dist_single_same _ _ _ _ _)
    simpa only [term,r,div_eq_inv_mul,Function.comp_def] using
      iso.lipschitzWith.comp_absolutelyContinuousOnInterval ((residual_ac F i).const_mul (sqrt (N:ℝ))⁻¹)
  have sum (S : Finset (Fin N)) : AbsolutelyContinuousOnInterval (fun s => ∑ i ∈ S, term i s) 0 T := by
    induction S using Finset.induction_on with
    | empty => simpa using (show ContDiff ℝ 1 (fun _ : ℝ => (0 : Grid N)) by
        fun_prop).contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := T)
    | insert i S hi ih => simpa [Finset.sum_insert hi] using (each i).fun_add ih
  apply (sum Finset.univ).congr
  intro s _
  ext i
  simp [term, gridR, rmsCoordinates, r]

private theorem prefix_decay {z : ℝ → State m} {τ T c ρ : ℝ}
    (F : IsFlow (circleInput N) y (1/sqrt m) τ T z)
    (gap : ∀ s ∈ Icc 0 T, Tube ρ (z 0) (z s) → ∀ g : Fin N → Fin m → ℝ, gridGates (z s) g →
      ∀ v, c*‖v‖^2 ≤ inner ℝ v (gramOp (gridGram τ (z s) g) v))
    {t : ℝ} (ht : t ∈ Icc 0 T) (pref : ∀ s ∈ Ico 0 t, Tube ρ (z 0) (z s)) :
    ‖gridR y (z t)‖ ≤ exp (-(c*t))*‖gridR y (z 0)‖ := by
  have hT := ht.1.trans ht.2
  have sq_id (s : ℝ) : ‖gridR y (z s)‖^2 = 2*loss (residual (circleInput N) y (1/sqrt m) (z s)) := by
    rw [gridR,rmsCoordinates_norm_sq,loss]; ring
  have ac : AbsolutelyContinuousOnInterval (fun s => ‖gridR y (z s)‖^2) 0 t := by
    simp_rw [sq_id]
    exact (((loss_ac F).const_mul 2).mono (by rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2))
  have bound := CircleFlowTracking.damped_comparison (k := 2*c) (M := 0) ht.1 ac (by
    filter_upwards [grid_ode F,volume.ae_ne t] with s hs hne hs'
    have hst : s ∈ Ico 0 t := ⟨hs'.1,lt_of_le_of_ne hs'.2 hne⟩
    have hm : s ∈ Icc 0 T := ⟨hs'.1,hs'.2.trans ht.2⟩
    obtain ⟨g,ad,dr⟩ := hs (by rwa [uIcc_of_le hT])
    rw [dr.norm_sq.deriv, inner_neg_right]
    linarith [gap s hm (pref s hst) g ad (gridR y (z s))])
  have id : exp (-(2*c*t)) = exp (-(c*t))^2 := by rw [sq,← exp_add]; congr 1; ring
  simp only [id,sub_zero,add_zero] at bound
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (exp_pos _).le (norm_nonneg _))).mp
    (by rwa [mul_pow])

/-- First-exit confinement for actual neuron coordinates with an arbitrary
training target. The radius budget is paid once, uniformly in the horizon. -/
theorem confinement {z : ℝ → State m} {τ T c ρ R : ℝ}
    (F : IsFlow (circleInput N) y (1/sqrt m) τ T z)
    (hn : 0 < N) (hτ : |τ|≤2) (hT : 0≤T) (hc : 0 < c) (hρ : 0 < ρ) (small : ρ≤1)
    (gap : ∀ s ∈ Icc 0 T, Tube ρ (z 0) (z s) → ∀ g : Fin N → Fin m → ℝ, gridGates (z s) g →
      ∀ v, c*‖v‖^2 ≤ inner ℝ v (gramOp (gridGram τ (z s) g) v))
    (init : ‖gridR y (z 0)‖≤R) (nonzero : ∀ j, 0 < length (z 0) j)
    (budget : 4*R/(sqrt m*c)<ρ/2) :
    ∀ t ∈ Icc 0 T, Tube ρ (z 0) (z t) ∧ ‖gridR y (z t)‖≤R*exp (-(c*t)) := by
  let S (p : Coord m) := Icc 0 T ∩
    {s : ℝ | (ρ/2)*length (z 0) p.1 ≤ |z s p-z 0 p|}
  have compact (p : Coord m) : IsCompact (S p) := by
    have cont : ContinuousOn (fun s => |z s p-z 0 p|) (Icc 0 T) := by
      simpa [uIcc_of_le hT] using ((F.ac p).continuousOn.sub continuousOn_const).abs
    exact isCompact_Icc.of_isClosed_subset
      (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have noexit : ¬ (⋃ p, S p).Nonempty := by
    intro ne
    obtain ⟨t, ht, first⟩ := (isCompact_iUnion compact).exists_isMinOn ne continuous_id.continuousOn
    obtain ⟨p,hp⟩ := mem_iUnion.mp ht
    have htime : t ∈ Icc 0 T := hp.1
    have allprev (s : ℝ) (hs : s ∈ Ico 0 t) : Tube ρ (z 0) (z s) := by
      apply CircleActualTracking.tube_of_coords hρ.le
      intro j l
      by_contra! bad
      exact hs.2.not_ge (isMinOn_iff.mp first s (mem_iUnion.mpr
        ⟨(j,l), ⟨hs.1,hs.2.le.trans htime.2⟩,bad.le⟩))
    have decay (s : ℝ) (hs : s ∈ Ico 0 t) : ‖gridR y (z s)‖ ≤ R*exp (-(c*s)) := by
      have h := prefix_decay F gap
        (show s ∈ Icc 0 T from ⟨hs.1,hs.2.le.trans htime.2⟩)
        (fun y hy => allprev y ⟨hy.1, hy.2.trans hs.2⟩)
      exact h.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left init (exp_pos _).le)
    have acp : AbsolutelyContinuousOnInterval (fun s => z s p) 0 t := (F.ac p).mono
      (by rw [uIcc_of_le hT,uIcc_of_le htime.1]; exact Icc_subset_Icc_right htime.2)
    have hR := (norm_nonneg _).trans init
    have hlen := (nonzero p.1).le
    have d := CircleFlowTracking.integrated_velocity (k := c) (C := (4*R/sqrt m)*length (z 0) p.1)
      htime.1 hc (by positivity) acp (by
        filter_upwards [F.compatible,volume.ae_ne t] with s hs neq hst
        have st : s ∈ Ico 0 t := ⟨hst.1,lt_of_le_of_ne hst.2 neq⟩
        obtain ⟨g,ad,dz⟩ := hs (by rw [uIcc_of_le hT]; exact ⟨hst.1,hst.2.trans htime.2⟩)
        rw [(dz p).deriv]
        have v := CircleActualTracking.coordinate_speed (z s) g (residual (circleInput N) y (1/sqrt m) (z s))
          hn hτ ad p.1 p.2
        have size := (CircleActualTracking.current_length (allprev s st) p.1).trans
          (mul_le_mul_of_nonneg_right (by linarith : 1+ρ ≤ 2) hlen)
        have fac : 0 ≤ 2/sqrt (m:ℝ) := by positivity
        apply v.trans
        change 2/sqrt m * ‖gridR y (z s)‖ * length (z s) p.1 ≤ _
        calc
          _ ≤ 2/sqrt m * (R*exp (-(c*s))) * (2*length (z 0) p.1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (decay s st) fac) size
              (by exact sqrt_nonneg _) (by positivity)
          _ = _ := by ring)
    have excl : (4*R/sqrt m)*length (z 0) p.1/c < (ρ/2)*length (z 0) p.1 := by
      convert mul_lt_mul_of_pos_right budget (nonzero p.1) using 1
      ring
    exact (d.trans_lt excl).not_ge hp.2
  have alltube (s : ℝ) (hs : s ∈ Icc 0 T) : Tube ρ (z 0) (z s) := by
    apply CircleActualTracking.tube_of_coords hρ.le
    intro j l
    by_contra! bad
    exact noexit ⟨s,mem_iUnion.mpr ⟨(j,l),hs,bad.le⟩⟩
  intro t ht
  refine ⟨alltube t ht,?_⟩
  have h := prefix_decay F gap ht
    (fun s hs => alltube s ⟨hs.1,hs.2.le.trans ht.2⟩)
  exact h.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left init (exp_pos _).le)


/-- A deterministic certificate common to all possible admissible gate choices
at every time, including a face where the AD convention changes. -/
structure Localized (y : Fin N → ℝ) (z : ℝ → State m) (τ T c ρ R : ℝ) : Prop where
  tube : ∀ t ∈ Icc 0 T, Tube ρ (z 0) (z t)
  decay : ∀ t ∈ Icc 0 T, ‖gridR y (z t)‖ ≤ R*exp (-(c*t))
  drift : ∀ t ∈ Icc 0 T, ∀ g : Fin N → Fin m → ℝ, gridGates (z t) g →
    ‖gramOp (gridGram τ (z t) g)-initialOp (N:=N) τ (z 0)‖ ≤ 112*ρ
  coercivity : ∀ t ∈ Icc 0 T, ∀ g : Fin N → Fin m → ℝ, gridGates (z t) g →
    ∀ v, c*‖v‖^2 ≤ inner ℝ v (gramOp (gridGram τ (z t) g) v)

/-- All data in the bootstrap concern the initial sample and the deterministic
population operator. The certificate simultaneously controls every time. -/
theorem localize {z : ℝ → State m} {τ T c ρ R : ℝ} (K : Op N)
    (F : IsFlow (circleInput N) y (1/sqrt m) τ T z)
    (hn : 0 < N) (hm : 0 < m) (hτ : |τ|≤2) (hT : 0≤T) (hc : 0 < c)
    (hρ : 0 < ρ) (small : ρ≤1)
    (energy : meanEnergy (z 0)≤4)
    (margin : ∀ i : Fin N, marginMass (z 0) ρ (circleInput N i)≤16*ρ)
    (pop : ∀ v, (2*c)*‖v‖^2 ≤ inner ℝ v (K v))
    (close : ‖initialOp (N:=N) τ (z 0)-K‖+112*ρ ≤ c)
    (init : ‖gridR y (z 0)‖≤R) (nonzero : ∀ j, 0 < length (z 0) j)
    (budget : 4*R/(sqrt m*c)<ρ/2) :
    Localized y z τ T c ρ R := by
  have gap (s : ℝ) (_ : s ∈ Icc 0 T) (tube : Tube ρ (z 0) (z s))
      (g : Fin N → Fin m → ℝ) (ad : gridGates (z s) g) (v : Grid N) :
      c*‖v‖^2 ≤ inner ℝ v (gramOp (gridGram τ (z s) g) v) := by
    apply CircleActualTracking.shifted_rayleigh K _ (e:=c) (by simpa [two_mul] using pop) _ v
    have motion := gram_motion hn hm hτ hρ.le small energy margin tube ad
    rw [norm_sub_rev]
    calc
      _ ≤ ‖gramOp (gridGram τ (z s) g)-initialOp (N:=N) τ (z 0)‖+
          ‖initialOp (N:=N) τ (z 0)-K‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 112*ρ + ‖initialOp (N:=N) τ (z 0)-K‖ := add_le_add_left motion _
      _ ≤ c := by rwa [add_comm]
  have h := confinement F hn hτ hT hc hρ small gap init nonzero budget
  exact ⟨fun t ht => (h t ht).1,fun t ht => (h t ht).2,
    fun t ht _ ad => gram_motion hn hm hτ hρ.le small energy margin (h t ht).1 ad,
    fun t ht => gap t ht (h t ht).1⟩

/-- On every prefix the time integral of the RMS training residual is bounded
by its initial value divided by the persistent contraction rate. -/
theorem area {z : ℝ → State m} {τ T c ρ R : ℝ}
    (F : IsFlow (circleInput N) y (1/sqrt m) τ T z) (h : Localized y z τ T c ρ R)
    (hc : 0 < c) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0:ℝ)..t, ‖gridR y (z s)‖) ≤ ‖gridR y (z 0)‖/c := by
  have hT := ht.1.trans ht.2
  have inc : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hnorm := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval ((grid_ac F).mono inc)
  have p := CircleSharpTracking.integrated_response (fun s => gridR y (z s)) (fun _ => 0)
    (k:=c) ht.1 hnorm intervalIntegrable_const (by
      filter_upwards [grid_ode F] with s hs hs'
      have hm : s ∈ Icc 0 T := ⟨hs'.1, hs'.2.trans ht.2⟩
      obtain ⟨g,ad,dr⟩ := hs (by rwa [uIcc_of_le hT])
      refine ⟨le_rfl,_,dr,?_⟩
      rw [inner_neg_right,mul_zero,add_zero]
      linarith [h.coercivity s hm g ad (gridR y (z s))])
  simp only [intervalIntegral.integral_zero,add_zero] at p
  apply (le_div_iff₀ hc).mpr
  linarith [norm_nonneg (gridR y (z t))]

/-- The exact target response to the population kernel, in RMS coordinates. -/
def reference (K : Op N) (v : Grid N) := CircleSmoothStatic.residual K v

/-- The realized initial operator error is kept separate from gate motion.
This comparison therefore retains the ordinary sample-mean scale. -/
theorem tracking {z : ℝ → State m} {τ T c ρ R : ℝ} (K : Op N)
    (F : IsFlow (circleInput N) y (1/sqrt m) τ T z) (h : Localized y z τ T c ρ R)
    (hc : 0 < c) (hρ : 0≤ρ) (hR : 0≤R) (hT : 0≤T)
    (pop : ∀ v, c*‖v‖^2≤ inner ℝ v (K v)) :
    let r := fun s => gridR y (z s)
    let f := reference K (r 0)
    let e := ‖initialOp (N:=N) τ (z 0)-K‖+112*ρ
    (∀ t ∈ Icc 0 T, ‖r t-f t‖ ≤ e*(‖r 0‖/c)) ∧
    (∀ᵐ t : ℝ, t ∈ Icc 0 T → ‖deriv r t-deriv f t‖ ≤ e*R+‖K‖*(e*(‖r 0‖/c))) := by
  intro r f e
  have he : 0≤e := add_nonneg (norm_nonneg _) (by positivity)
  have df : ∀ t, HasDerivAt f (-(K (f t))) t := CircleSmoothStatic.residual_deriv _ _
  have near (t : ℝ) (ht : t ∈ Icc 0 T) (g) (ad : gridGates (N:=N) (z t) g) :
      ‖K-gramOp (gridGram τ (z t) g)‖ ≤ e := by
    rw [norm_sub_rev]
    calc
      _ ≤ ‖gramOp (gridGram τ (z t) g)-initialOp (N:=N) τ (z 0)‖+
          ‖initialOp (N:=N) τ (z 0)-K‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 112*ρ + ‖initialOp (N:=N) τ (z 0)-K‖ := add_le_add_left (h.drift t ht g ad) _
      _ = e := add_comm _ _
  have track (t : ℝ) (ht : t ∈ Icc 0 T) : ‖r t-f t‖ ≤ e*(‖r 0‖/c) := by
    have inc : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have ar := (grid_ac F).mono inc
    have af := (CircleSmoothStatic.residual_contDiff K (r 0)).contDiffOn.absolutelyContinuousOnInterval
      (a:=0) (b:=t)
    have ab := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (ar.fun_sub af)
    have hb := CircleSharpTracking.frozen_error_balance r f K ht.1 he ab
      ar.continuousOn.norm.intervalIntegrable (by simp [f, reference]) pop (by
        filter_upwards [grid_ode F] with s hs hs'
        have hm : s ∈ Icc 0 T := ⟨hs'.1, hs'.2.trans ht.2⟩
        obtain ⟨g,ad,dr⟩ := hs (by rwa [uIcc_of_le hT])
        exact ⟨_,dr,df s,near s hm g ad⟩)
    have non := intervalIntegral.integral_nonneg (μ:=volume) ht.1 (fun s _ => norm_nonneg (r s-f s))
    have bd := mul_le_mul_of_nonneg_left (area F h hc ht) he
    exact (le_add_of_nonneg_right (mul_nonneg hc.le non)).trans (hb.trans bd)
  refine ⟨track,?_⟩
  filter_upwards [grid_ode F] with t hode ht
  obtain ⟨g,ad,dr⟩ := hode (by rwa [uIcc_of_le hT])
  let A := gramOp (gridGram τ (z t) g)
  have dr' : deriv r t = -A (r t) := dr.deriv
  rw [dr',(df t).deriv]
  have eqn : -A (r t)- -K (f t) = (K-A) (r t)-K (r t-f t) := by simp; abel
  rw [eqn]
  have hr : ‖r t‖ ≤ R := (h.decay t ht).trans (mul_le_of_le_one_right hR (exp_le_one_iff.mpr (by
    have := mul_nonneg hc.le ht.1; linarith)))
  exact (norm_sub_le _ _).trans (add_le_add
    (((K-A).le_opNorm _).trans (mul_le_mul (near t ht g ad) hr (norm_nonneg _) he))
    ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (track t ht) (norm_nonneg _))))

end CircleFiniteWidth.ReLULocalization
