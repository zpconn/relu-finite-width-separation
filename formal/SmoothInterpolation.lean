module
public import SmoothGoodDynamics
import all SmoothGoodDynamics
import all SmoothProblem
import all MirrorParity
import all MirrorDrift
import all SmoothKernelMotion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! On the coercivity event the entire network interpolates in its limiting
parameters. Restarting each displacement estimate after the forcing tail becomes
small avoids a width restriction in the deterministic continuation theorem. -/
public section
noncomputable section
open Real Set Filter MeasureTheory MirrorParity CircleSmoothJets
open CircleFiniteWidth.SmoothKernelMotion CircleFiniteWidth.SmoothStaticAtom CircleTangentDrift
open scoped Topology
namespace CircleFiniteWidth.SmoothGoodDynamics

private theorem raw_continuous {N L : ℕ} {M : Model} {τ : ℝ} {z : Fin L → Param}
    {y : Fin N → ℝ} {P Q : Fin L → ℝ → Param} (s : Paths M τ z y P Q) :
    ContinuousOn (rawR M z y P Q) (Ici 0) := by
  apply continuousOn_pi.mpr
  intro i t ht
  exact ((CircleSmoothDuhamel.output_ode τ (kick L) (fun j => training M z j i) (training M z)
    (rawR M z y P Q t) P Q (fun j => s.positive_ode j t ht)
    (fun j => s.negative_ode j t ht)).sub_const (y i)).continuousAt.continuousWithinAt

private theorem area_integrable {N : ℕ} {r : ℝ → Fin N → ℝ} (hc : ContinuousOn r (Ici 0))
    {U : ℝ} (area : ∀ t≥0, residualArea r t≤U) : IntegrableOn r (Ioi 0) := by
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (b:=fun n : ℕ => (n:ℝ)) U 0
    _ tendsto_natCast_atTop_atTop (Eventually.of_forall (fun n => area n (Nat.cast_nonneg n)))
  intro n
  have hh : ContinuousOn r (Icc 0 (n:ℝ)) := hc.mono (fun _ hx => hx.1)
  exact (hh.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Every neuron driven by an integrable physical residual has a parameter
limit, even when the initial segment moves over a large distance. -/
theorem neuron_converges {N : ℕ} {r : ℝ → Fin N → ℝ} {P : ℝ → Param}
    (τ ε A : ℝ) (x : Fin N → Site) (hA : 0≤A) (hc : ContinuousOn r (Ici 0))
    (hr : IntegrableOn r (Ioi 0)) (gf : ∀ v p, ‖field τ v x p‖≤A*‖v‖*(1+‖p‖))
    (ode : ∀ t≥0, HasDerivAt P (ε • field τ (r t) x (P t)) t) :
    Tendsto P atTop (𝓝 (limUnder atTop P)) := by
  have ht := (tendsto_integral_Ioi_zero (f:=fun t => ‖r t‖) (μ:=volume)
    (tendsto_id (α:=ℝ))).const_mul (|ε| *A)
  have small : ∀ᶠ S : ℝ in atTop, |ε| *A*(∫ t in Ioi S, ‖r t‖)≤1/2 :=
    (ht.eventually_lt_const (by norm_num : (|ε| *A)*0 < 1/2)).mono fun _ h => h.le
  obtain ⟨S,hS,hsmall⟩ := ((eventually_ge_atTop (0:ℝ)).and small).exists
  have hi : IntegrableOn (fun t => ‖r t‖) (Ioi S) := (hr.mono_set (Ioi_subset_Ioi hS)).norm
  let rr := fun t => r (t+S)
  let pp := fun t => P (t+S)
  have shifted (t : ℝ) (ht : 0≤t) : |ε| *A*residualArea rr t≤1/2 := by
    have area : residualArea rr t≤∫ u in Ioi S, ‖r u‖ := by
      unfold residualArea rr
      rw [intervalIntegral.integral_comp_add_right (fun u => ‖r u‖) S,zero_add,
        intervalIntegral.integral_of_le (by linarith : S≤t+S)]
      exact setIntegral_mono_set hi (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hu => hu.1)
    exact (mul_le_mul_of_nonneg_left area (mul_nonneg (abs_nonneg ε) hA)).trans hsmall
  have tail (u : ℝ) (hu : S≤u) : 1+‖P u‖≤2*(1+‖P S‖) := by
    let t := u-S
    have ht : 0≤t := sub_nonneg.mpr hu
    have rcont : ContinuousOn rr (Icc 0 t) :=
      hc.comp (continuous_id.add continuous_const).continuousOn (fun q hq => by change 0≤q+S;linarith [hq.1])
    have pder (a : ℝ) (ha : a∈Icc 0 t) : HasDerivAt pp (ε • field τ (rr a) x (pp a)) a := by
      simpa only [pp,rr,Function.comp_def,one_smul] using!
        (ode (a+S) (by linarith [ha.1])).scomp a ((hasDerivAt_id a).add_const S)
    have dis := displacement_of_small_kick x rr pp ht hA rcont pder gf (shifted t ht) t ⟨ht,le_rfl⟩
    have ps : pp 0=P S := by simp [pp]
    have pt : pp t=P u := by simp [pp,t]
    rw [pt,ps] at dis
    have step := mul_le_mul_of_nonneg_right (shifted t ht) (by positivity : 0≤1+‖P S‖)
    linarith [norm_le_norm_sub_add (P u) (P S)]
  let V := fun t => ε • field τ (r t) x (P t)
  have pc : ContinuousOn P (Ici 0) := fun t ht => (ode t ht).continuousAt.continuousWithinAt
  have vc : ContinuousOn V (Ici 0) := ((field_contDiff_one τ x).continuous.comp_continuousOn
    (hc.prodMk pc)).const_smul ε
  have vi : IntegrableOn V (Ioi S) := by
    apply (hi.const_mul (|ε| *A*(2*(1+‖P S‖)))).mono'
      ((vc.mono (fun _ h => hS.trans (le_of_lt h))).aestronglyMeasurable measurableSet_Ioi)
    apply (ae_restrict_iff' measurableSet_Ioi).2
    apply ae_of_all
    intro t ht
    change ‖ε • field τ (r t) x (P t)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    have hh := mul_le_mul_of_nonneg_left ((gf (r t) (P t)).trans (mul_le_mul_of_nonneg_left (tail t (le_of_lt ht))
      (mul_nonneg hA (norm_nonneg _)))) (abs_nonneg ε)
    exact hh.trans_eq (by ring)
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t ht => ode t (hS.trans (le_of_lt ht))) vi

private theorem res_cont {N L : ℕ} (e : ℝ) (x : Fin L → Fin N → Site) (y : Fin N → ℝ) :
    Continuous (fun v : (Fin L → Param) × (Fin L → Param) => residual e x y v.1 v.2) := by
  have neuron (u : Site) : Continuous (fun p : Param => p.1*val u p.2) := by
    have w : Continuous (fun p : Param => MirrorParity.dot p.2 u.x) :=
      (continuous_const.mul (continuous_fst.comp continuous_snd)).add
        (continuous_const.mul (continuous_snd.comp continuous_snd))
    exact continuous_fst.mul (u.smooth.continuous.comp w)
  apply continuous_pi
  intro i
  apply Continuous.sub _ continuous_const
  apply continuous_const.mul
  apply continuous_finsetSum
  intro j _
  exact ((neuron (x j i)).comp ((continuous_apply j).comp continuous_fst)).add
    ((neuron (x j i)).comp ((continuous_apply j).comp continuous_snd))

/-- Finite integrated residual suffices for genuine parameter interpolation in
these linearly growing physical fields. Every neuron, including its hidden
coordinates, converges on its own path. -/
theorem interpolate_of_area {N L : ℕ} {M : Model} {τ : ℝ} {z : Fin L → Param}
    {y : Fin N → ℝ} {P Q : Fin L → ℝ → Param} (s : Paths M τ z y P Q)
    {A U : ℝ} (hA : 0≤A)
    (gf : ∀ j (v : Fin N → ℝ) p, ‖field τ v (training M z j) p‖ ≤ A*‖v‖*(1+‖p‖))
    (area : ∀ t≥0, residualArea (rawR M z y P Q) t≤U) :
    Tendsto (rawR M z y P Q) atTop (𝓝 0) ∧ ∃ p q : Fin L → Param,
      (∀ j, Tendsto (P j) atTop (𝓝 (p j))) ∧ (∀ j, Tendsto (Q j) atTop (𝓝 (q j))) ∧
      residual (kick L) (training M z) y p q=0 := by
  let p := fun j => limUnder atTop (P j)
  let q := fun j => limUnder atTop (Q j)
  have co := raw_continuous s
  have int := area_integrable co area
  have pl (j : Fin L) : Tendsto (P j) atTop (𝓝 (p j)) :=
    neuron_converges τ (kick L) A (training M z j) hA co int (gf j) (s.positive_ode j)
  have ql (j : Fin L) : Tendsto (Q j) atTop (𝓝 (q j)) :=
    neuron_converges τ (kick L) A (training M z j) hA co int (gf j) (s.negative_ode j)
  have pl' : Tendsto (fun t j => P j t) atTop (𝓝 p) := tendsto_pi_nhds.mpr pl
  have ql' : Tendsto (fun t j => Q j t) atTop (𝓝 q) := tendsto_pi_nhds.mpr ql
  have pair : Tendsto (fun t => ((fun j => P j t),(fun j => Q j t))) atTop (𝓝 (p,q)) := pl'.prodMk_nhds ql'
  have l : Tendsto (rawR M z y P Q) atTop (𝓝 (residual (kick L) (training M z) y p q)) := by
    have h := ((res_cont (N:=N) (L:=L) (kick L) (training M z) y).tendsto (p,q)).comp pair
    simpa only [rawR,Function.comp_def] using! h
  have int' : IntegrableAtFilter (rawR M z y P Q) atTop volume := ⟨Ioi 0,Ioi_mem_atTop _,int⟩
  have eq := int'.eq_zero_of_tendsto (by
    intro a ha
    obtain ⟨c,hc⟩ := mem_atTop_sets.1 ha
    rw [←top_le_iff,←volume_Ici (a:=c)]
    exact measure_mono hc) l
  exact ⟨by simpa only [eq] using l,p,q,pl,ql,eq⟩

/-- Every good seed in the common coercivity event interpolates for each
rate and every physical solution, without a width-dependent small-kick premise. -/
theorem interpolate_on_trainsOn {N L : ℕ} {M : Model} {rates : Bool → ℝ} {z : Fin L → Param}
    {y : Fin N → ℝ} {P Q : Fin L → ℝ → Param} {D : ℝ} (hD : 1≤D) (model : jets M D)
    {R : ℕ} {lam : ℝ} {b : Bool} (s : Paths M (rates b) z y P Q)
    (g : SmoothBootstrap.TrainsOn R rates (training M z) y lam z) :
    Tendsto (rawR M z y P Q) atTop (𝓝 0) ∧ ∃ p q : Fin L → Param,
      (∀ j, Tendsto (P j) atTop (𝓝 (p j))) ∧ (∀ j, Tendsto (Q j) atTop (𝓝 (q j))) ∧
      residual (kick L) (training M z) y p q=0 := by
  obtain ⟨A,B,K,hA,_,_,bounds⟩ := uniform_site_bounds N (rates b) D hD
  have tr (j i) := model (z j) (circleGrid N i) (grid_coordinates i).1 (grid_coordinates i).2
  let u := M.site 0 (anglePoint 0)
  have hu : SiteBounds D u := model 0 _ (angle_coordinates 0).1 (angle_coordinates 0).2
  apply interpolate_of_area s hA (fun j v p => (bounds u u _ hu hu (tr j) v p p).1)
  exact (bootstrap_inputs s g).2

end CircleFiniteWidth.SmoothGoodDynamics
