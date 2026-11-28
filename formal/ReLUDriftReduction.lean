module
public import ReLUProjectedDrift
public import ReLUUniformTracking
public import ReLUStaticCentering
public import ReLUEndpointAssembly
public import ReLUGateSelection
import all ReLUProjectedDrift
import all ReLUUniformTracking
import all ReLUMirroredLocalization
import all ReLUExperiment
import all SmoothBias
import all SmoothStaticAtom
import all SmoothStaticTaylor
import Mathlib.Tactic

/-! The unconditional, signed endpoint shortfall differs from the mean of
the projected physical kernel motion on the actual initialization event
by o(1/√m). Integrability across seeds follows from the endpoint identity
even when the available compatible gates were selected separately per seed. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set Real CircleTangentDrift
open scoped Topology
namespace CircleFiniteWidth.ReLUProjectedDrift
open ReLUExperiment ReLULocalization ReLUMirroredLocalization ReLUUniformTracking
open SmoothStaticAtom CircleSmoothStatic ReLUTubeProbability

abbrev GateFamily (N L : ℕ) := Bool → Sample L → ℝ → Fin N → Fin (L+L) → ℝ

def integralDefect {N L : ℕ} (y : Fin N → ℝ) (Z : Trajectories L)
    (g : GateFamily N L) (q : Bool) (s : Sample L) :=
  ∫ t in Ioi 0, defect y (SmoothBias.rate q) (initial s) (Z q s t) (g q s t)

theorem empirical_static {N L : ℕ} (hL : 0<L) (τ : ℝ) (y : Fin N → ℝ) (s : Sample L) :
    observable (rmsCoordinates y) none (empiricalAtom N .frozen τ s) = staticReadout y τ (initial s) := by
  rw [empirical_live_operators hL]; rfl

theorem physical_gates {N L : ℕ} {Z : Trajectories L} {y : Fin N → ℝ} (P : Physical y Z) :
    ∃ g : GateFamily N L, ∀ q s, Represents y (SmoothBias.rate q) (Z q s) (g q s) := by
  choose g hg using fun q s => exists_representative (P.flow q s)
  exact ⟨g,hg⟩

theorem borel_physical_gates {N L : ℕ} {Z : Trajectories L} {y : Fin N → ℝ} (P : Physical y Z) :
    ∃ g : GateFamily N L, (∀ q, Measurable (Function.uncurry (g q))) ∧
      ∀ q s, Represents y (SmoothBias.rate q) (Z q s) (g q s) := by
  choose g mg rep using ReLUGateSelection.physical_gates P
  exact ⟨fun q s t => g q (s,t),mg,rep⟩

private theorem typical_budget {N : ℕ} [NeZero N] (y : Fin N → ℝ) :
    ∀ᶠ L : ℕ in atTop, radius y L ≤ 1 ∧ 2*(1/sqrt (widthRoot L))+112*radius y L ≤ contraction N := by
  have hr : Tendsto (radius y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop widthRoot_infty
  have hu : Tendsto (fun L => 1/sqrt (widthRoot L)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp widthRoot_infty)
  exact (hr.eventually_le_const (by norm_num : (0:ℝ)<1)).and
    (((hu.const_mul 2).add (hr.const_mul 112)).eventually_le_const
      (by simpa using contraction_pos (NeZero.pos N)))

private def shift {N L : ℕ} (y : Fin N → ℝ) (q : Bool) (s : Sample L) :=
  staticReadout y (SmoothBias.rate q) (initial s) -
    observable (rmsCoordinates y) none (populationAtom N .frozen (SmoothBias.rate q))

private theorem shift_integrable {N L : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (hL : 0<L)
    (y : Fin N → ℝ) {Z : Trajectories L} (P : Physical y Z) (q : Bool)
    (loc : ∀ s ∈ typicalSet y L, Localized y (Z q s) (SmoothBias.rate q) 0 (contraction N)
      (radius y L) (initialSize y)) :
    IntegrableOn (shift y q) (typicalSet y L) (law L) := by
  let k := contraction N
  have hk : 0<k := contraction_pos (by omega)
  have pop : Coercive k (populationAtom N .frozen (SmoothBias.rate q)).1 := by
    rw [←population_kernel]
    exact fun v => (mul_le_mul_of_nonneg_right (by linarith : k≤2*k) (sq_nonneg _)).trans (kernel_coercive hn ho q v)
  have core (s : Sample L) (hs : s∈typicalSet y L) :
      Coercive k (empiricalAtom N .frozen (SmoothBias.rate q) s).1 := by
    rw [empirical_live_operators hL]
    have h := (loc s hs).coercivity 0 ⟨le_rfl,le_rfl⟩ _ (startGates_admissible (Z q s 0))
    intro v
    simpa only [initialOp,P.initial,k] using h v
  have H := integrable_static_on_good SmoothCoercivity.gaussianParam (atom_L2 frozen_growth (SmoothBias.rate q))
    hk pop (rmsCoordinates y) (typicalSet_measurable y hL) core (show admissible none by trivial)
  change IntegrableOn (fun s => observable (rmsCoordinates y) none (empiricalAtom N .frozen (SmoothBias.rate q) s)
    - observable (rmsCoordinates y) none (populationAtom N .frozen (SmoothBias.rate q))) (typicalSet y L) (law L) at H
  simp_rw [empirical_static hL] at H
  exact H

private theorem static_signed {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (y : Fin N → ℝ) (q : Bool) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ L : ℕ in atTop,
    |∫ s in typicalSet y L, shift y q s ∂law L| ≤ C/(L+L:ℝ) := by
  have hk := contraction_pos (NeZero.pos N)
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have hp : 0<radiusFactor y := by unfold radiusFactor; positivity
  obtain ⟨C,hC,H⟩ := centered_on_sampleGood hn ho hp q y
  exact ⟨C,hC,H.mono fun _ h => h none (by trivial)⟩

/-- At the two matched rates the empirical projector is allowed to depend on
the common seed. This reduction leaves just the localized projected drift
to be evaluated by the boundary layer. -/
theorem physical_reduction {N : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (y : Fin N → ℝ)
    (Z : (L : ℕ) → Trajectories L) (P : ∀ L, Physical y (Z L))
    (g : (L : ℕ) → GateFamily N L)
    (rep : ∀ L q s, Represents y (SmoothBias.rate q) (Z L q s) (g L q s)) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*(shortfall y (Z L) -
      ∫ s in typicalSet y L, SmoothBias.paired N (fun q => integralDefect y (Z L) (g L) q s) ∂law L))
      atTop (𝓝 0) := by
  have hN : 0 < N := by omega
  let c := SmoothBias.reference .frozen y none
  obtain ⟨E,hE,bad⟩ := typicalSet_failure y 80
  have weak : ∀ᶠ L : ℕ in atTop, (law L).real (typicalSet y L)ᶜ ≤ E/(L:ℝ)^80 := bad.mono fun L b =>
    b.trans (by by_cases hl : L=0; · simp [hl]
                exact div_le_div_of_nonneg_left hE (by positivity : 0<(L:ℝ)^80)
                  (pow_le_pow_left₀ (Nat.cast_nonneg L) (by linarith [Nat.cast_nonneg (α:=ℝ) L]) _))
  have exc := discard_exceptional y hN c Z P (typicalSet y) E hE weak
  obtain ⟨C₀,h₀,S₀⟩ := static_signed hn ho y false
  obtain ⟨C₁,h₁,S₁⟩ := static_signed hn ho y true
  let sterm (L : ℕ) := (N:ℝ)^2*((∫ s in typicalSet y L, shift y false s ∂law L) -
    ∫ s in typicalSet y L, shift y true s ∂law L)
  have st : Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*sterm L) atTop (𝓝 0) := by
    have limit : Tendsto (fun L : ℕ => ((N:ℝ)^2*(C₀+C₁))/widthRoot L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop widthRoot_infty
    apply squeeze_zero_norm' _ limit
    filter_upwards [S₀,S₁,eventually_gt_atTop (0:ℕ)] with L s₀ s₁ hL
    have hr := widthRoot_pos hL
    have sq := widthRoot_sq L
    have ws : sqrt (2*(L:ℝ)) = widthRoot L := by rw [←sq,sqrt_sq hr.le]
    have bd := (abs_sub _ _).trans (add_le_add s₀ s₁)
    rw [Real.norm_eq_abs,abs_mul,ws,abs_of_pos hr]
    unfold sterm
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bd (sq_nonneg _)) hr.le).trans_eq
    rw [←add_div,←two_mul,←sq]
    field_simp
  have lawEnd := endpoint_rms y hN c
  obtain ⟨_,_,mom⟩ := lawEnd
  have joined := exc.sub st
  rw [sub_zero] at joined
  apply joined.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),typical_localization hn ho y,typical_budget y] with L hL loc b
  let G := typicalSet y L
  let D := fun s => c-contrast N (Z L) s
  let V := fun s => SmoothBias.paired N (fun q => integralDefect y (Z L) (g L) q s)
  let S := fun s : Sample L => (N:ℝ)^2*(shift y false s-shift y true s)
  have eq (s : Sample L) (hs : s ∈ G) : V s = D s + S s := by
    have H (q : Bool) := (endpoint_subtraction hn ho hL (P L)
      (seed_bounds hL y (by positivity) hs) b.1 b.2 q (rep L q s)).2
    change ∀ q, endpoint (Z L) q s - staticReadout y (SmoothBias.rate q) (initial s) = -integralDefect y (Z L) (g L) q s at H
    unfold V D S c contrast SmoothBias.reference SmoothBias.paired shift
    linarith only [congrArg (fun x : ℝ => (N:ℝ)^2*x) (H false),
      congrArg (fun x : ℝ => (N:ℝ)^2*x) (H true)]
  have hi : Integrable D (law L) := ((mom L hL (Z L) (P L)).1).integrable (by norm_num)
  have hcont : Integrable (contrast N (Z L)) (law L) :=
    ((integrable_const c).sub hi).congr (ae_of_all _ fun _ => sub_sub_cancel _ _)
  have sg (q : Bool) := shift_integrable hn ho hL y (P L) q (fun s hs => loc _ (P L) s hs q 0 le_rfl)
  have hS : IntegrableOn S G (law L) := ((sg false).sub (sg true)).const_mul _
  have equiv : ∫ s in G, V s ∂law L = (∫ s in G, D s ∂law L) + sterm L := by
    rw [setIntegral_congr_fun (typicalSet_measurable y hL) eq,integral_add hi.restrict hS]
    congr 1
    simp only [S,sterm,integral_const_mul,integral_sub (sg false) (sg true),G]
  have hh : shortfall y (Z L)=(∫ s in G,D s ∂law L)+∫ s in Gᶜ,D s ∂law L := by
    rw [integral_add_compl (typicalSet_measurable y hL) hi]
    unfold D
    rw [integral_sub (integrable_const _) hcont,integral_const]
    simp [shortfall,ReLUExperiment.slope,c]
  change sqrt (2*(L:ℝ))*(∫ s in Gᶜ,D s ∂law L)-sqrt (2*(L:ℝ))*sterm L =
    sqrt (2*(L:ℝ))*(shortfall y (Z L) - ∫ s in G,V s ∂law L)
  rw [hh,equiv]
  ring

end CircleFiniteWidth.ReLUProjectedDrift
