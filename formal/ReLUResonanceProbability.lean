module
public import ReLUConditional
public import ReLUSectorCount
import all ReLUConditional
import all ReLUSectorCount
import all ReLUResonance
import all ReLUErlang
import all SmoothCoercivity
import all CircleKernelIdentification
import Mathlib.Tactic

/-! Unconditional anti-concentration of the actual initial empirical Gram
fluctuation on the original mirrored Gaussian probability space. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Real MirrorParity CircleKernelIdentification
open CircleFiniteWidth.ReLUResonance CircleFiniteWidth.ReLUConditional
open CircleFiniteWidth.ReLUErlang CircleFiniteWidth.ReLUSectorCount
open CircleFiniteWidth.SmoothCoercivity
open scoped ENNReal Topology
namespace CircleFiniteWidth.ReLUResonanceProbability

private theorem prod_bound {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) (ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set (Ω × W)) (hE : MeasurableSet E) (bad : Set W) (hb : MeasurableSet bad)
    (B : ℝ≥0∞) (good : ∀ w∉bad, μ ((fun x => (x,w)) ⁻¹' E) ≤ B) :
    μ.prod ν E ≤ B + ν bad := by
  rw [Measure.prod_apply_symm hE]
  calc _ ≤ ∫⁻ w, B + bad.indicator (fun _ => (1:ℝ≥0∞)) w ∂ν := by
         apply lintegral_mono;intro w
         change μ _ ≤ B+bad.indicator (fun _ => 1) w
         by_cases hw : w∈bad
         · rw [Set.indicator_of_mem hw]
           exact (prob_le_one).trans (le_add_self)
         · simpa [hw] using good w hw
       _ = _ := by rw [lintegral_add_left measurable_const,lintegral_indicator hb];simp

private theorem measurable_marked_card {L : ℕ} :
    Measurable (fun w : Fin L → Plane => ((marked w).card : ℝ)) := by
  classical
  have eq (w : Fin L → Plane) : ((marked w).card:ℝ) = ∑ j, mark (w j) := by
    simp [mark,Set.indicator,marked,Finset.sum_boole]
  simp_rw [eq]
  exact Finset.measurable_sum _ fun j _ => (measurable_const.indicator cone_measurable).comp (measurable_pi_apply j)

theorem projection_probability {L : ℕ} (hL : 96 ≤ L) {a b τ ε : ℝ} (hab : b<a)
    (hτ : 0<τ) (hε : 0<ε) (δ : ℝ) :
    (samples gaussianParam L).real {z | |staticProjection a b τ ε z| ≤ δ} ≤
      (bound (L/48) (-driveIntegral a b*τ/(3*(L:ℝ)*ε)) δ).toReal +
        2*exp (-(1/288)*(L:ℝ)) := by
  classical
  let n := L/48
  have hn : 0<n := by dsimp [n];omega
  have hp : 0<L := by omega
  let : IsProbabilityMeasure standardPair := (inferInstance : IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  let : IsProbabilityMeasure (reads (Fin L)) := (inferInstance : IsProbabilityMeasure (Measure.pi _))
  let μ := samples standardPair L
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ Plane (Fin L)
  have laws : MeasurePreserving e (samples gaussianParam L) ((reads (Fin L)).prod μ) :=
    measurePreserving_arrowProdEquivProdArrow ℝ Plane (Fin L) (fun _ => gaussianReal 0 1) (fun _ => standardPair)
  let E : Set ((Fin L→ℝ) × (Fin L→Plane)) := {x | |staticProjection a b τ ε (e.symm x)| ≤ δ}
  have mE : MeasurableSet E := by
    have h : Measurable (fun x => staticProjection a b τ ε (e.symm x)) := (measurable_projection hab τ ε).comp e.symm.measurable
    apply measurableSet_le _ measurable_const;fun_prop
  let bad := {w : Fin L→Plane | ((marked w).card:ℝ)<L/12}
  have mb : MeasurableSet bad := measurableSet_lt measurable_marked_card measurable_const
  let B := bound n (-driveIntegral a b*τ/(3*(L:ℝ)*ε)) δ
  have p := prod_bound (reads (Fin L)) μ E mE bad mb B (by
    intro w hw
    have large : (L:ℝ)/12≤((marked w).card:ℝ) := not_lt.mp hw
    have enough : 2*(n+1) ≤ (marked w).card := by
      have h' : L≤12*(marked w).card := by exact_mod_cast (show (L:ℝ)≤12*((marked w).card:ℝ) by linarith)
      dsimp [n];omega
    obtain ⟨S,hsub,hcard⟩ := Finset.exists_subset_card_eq enough
    apply readouts_given_hidden S hn hcard hab hτ hε hp w _ δ
    intro j hj
    apply in_sector
    exact (Finset.mem_filter.mp (hsub hj)).2)
  have eq : {z : Fin L → Param | |staticProjection a b τ ε z| ≤ δ} = e ⁻¹' E := by
    ext z;change _ ↔ |staticProjection a b τ ε (e.symm (e z))|≤δ;rw [e.symm_apply_apply];rfl
  have bb : B≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [measureReal_def,eq,laws.measure_preimage mE.nullMeasurableSet]
  apply (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨bb,measure_ne_top _ _⟩) p).trans
  rw [ENNReal.toReal_add bb (measure_ne_top _ _)]
  exact add_le_add le_rfl (low_count hp)


def kick (L : ℕ) := 1/sqrt (2*(L:ℝ))
def height (a b τ : ℝ) := 30/(-driveIntegral a b*τ)

/-- The scaled density is uniformly bounded on the count event. The displayed
exponential accounts for every excluded hidden-weight configuration. -/
theorem uniform_small_ball {L : ℕ} (hL : 96≤L) {a b τ δ : ℝ} (hab : b<a) (hτ : 0<τ)
    (hδ : 0≤δ) :
    (samples gaussianParam L).real {z | |staticProjection a b τ (kick L) z|≤δ} ≤
      height a b τ*δ + 2*exp (-(1/288)*(L:ℝ)) := by
  let n := L/48
  have hn : 0<n := by dsimp [n];omega
  have hL' : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hε : 0<kick L := by unfold kick;positivity
  have hC : 0 < -driveIntegral a b*τ := mul_pos (neg_pos.mpr (drive_neg hab)) hτ
  apply (projection_probability hL hab hτ hε δ).trans
  apply add_le_add_left
  let c := -driveIntegral a b*τ/(3*(L:ℝ)*kick L)
  have hc : 0<c := by dsimp [c];positivity
  have root : 0<sqrt (2*π*(n:ℝ)) := by positivity
  change (bound n c δ).toReal ≤ _
  rw [bound,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  have hl : (L:ℝ) ≤ 96*n := by exact_mod_cast (show L≤96*n by dsimp [n];omega)
  have hrate : L*kick L ≤ sqrt (L:ℝ) := by
    simp only [kick,mul_one_div]
    rw [div_le_iff₀ (by positivity)]
    calc (L:ℝ) = sqrt (L:ℝ)*sqrt (L:ℝ) := (Real.mul_self_sqrt hL'.le).symm
         _ ≤ _ := ?_
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply sqrt_le_sqrt;linarith
  have hratio : sqrt (L:ℝ) ≤ 10*sqrt (2*π*(n:ℝ)) := by
    have hπ := mul_lt_mul_of_pos_right pi_gt_three hn'
    nlinarith only [hπ,hl,Real.sq_sqrt hL'.le,Real.sq_sqrt (show 0≤2*π*(n:ℝ) by positivity),root,sqrt_nonneg (L:ℝ),
      sq_nonneg (sqrt (L:ℝ)-10*sqrt (2*π*(n:ℝ)))]
  have hb := mul_le_mul_of_nonneg_right (hrate.trans hratio) hδ
  let C := -driveIntegral a b*τ
  have Cp : 0<C := hC
  let d := sqrt (2*π*(n:ℝ))
  have dp : 0<d := root
  change 1/(2*d)*(2*δ/(C/(3*(L:ℝ)*kick L))) ≤ 30/C*δ
  rw [show 1/(2*d)*(2*δ/(C/(3*(L:ℝ)*kick L))) =
      (3*((L:ℝ)*kick L*δ))/(C*d) by field_simp]
  rw [div_le_iff₀ (mul_pos Cp dp)]
  rw [show 30/C*δ*(C*d)=30*d*δ by field_simp]
  linarith only [show L*kick L*δ≤10*d*δ from hb]



private theorem tail_zero :
    Tendsto (fun L : ℕ => 2*exp (-(1/288)*(L:ℝ))) atTop (𝓝 0) := by
  have n : Tendsto (fun L : ℕ => (1/288:ℝ)*(L:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  simpa only [Function.comp_def,neg_mul, mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp n))

/-- Errors may depend on the complete seed, including the retained Gaussian
squares. No independence, atomlessness of the error, or CLT is required. -/
theorem perturbed_vanishing_ball {a b τ : ℝ} (hab : b<a) (hτ : 0<τ)
    (E : (L : ℕ) → (Fin L → Param) → ℝ) (radius : ℕ → ℝ)
    (hr : Tendsto radius atTop (𝓝 0))
    (he : ∀ δ>0, Tendsto (fun L => (samples gaussianParam L).real {z | δ < |E L z|}) atTop (𝓝 0)) :
    Tendsto (fun L => (samples gaussianParam L).real
      {z | |staticProjection a b τ (kick L) z+E L z|≤radius L}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let H := height a b τ
  have hH : 0<H := by dsimp [H,height];exact div_pos (by norm_num) (mul_pos (neg_pos.mpr (drive_neg hab)) hτ)
  let d := η/(8*H)
  have hd : 0<d := by dsimp [d];positivity
  have hd' : H*(2*d)=η/4 := by dsimp [d];field_simp;norm_num
  filter_upwards [eventually_ge_atTop 96,(he d hd).eventually_lt_const (by linarith : 0<η/4),
    tail_zero.eventually_lt_const (by linarith : 0<η/4),hr.eventually_lt_const hd] with L hL hE ht hrad
  let μ := samples gaussianParam L
  let Z := @staticProjection L a b τ (kick L)
  have sub : {z | |Z z+E L z|≤radius L} ⊆ {z | d < |E L z|} ∪ {z | |Z z|≤2*d} := by
    intro z hz
    by_cases hz' : d < |E L z|
    · exact Or.inl hz'
    · apply Or.inr
      calc |Z z| = |(Z z+E L z)-E L z| := by ring_nf
           _ ≤ |Z z+E L z| + |E L z| := abs_sub _ _
           _ ≤ 2*d := by linarith [show |Z z+E L z|≤radius L from hz,le_of_not_gt hz']
  have measure_le := (measureReal_mono (μ:=μ) sub).trans (measureReal_union_le _ _)
  have stat := uniform_small_ball hL hab hτ (show 0≤2*d by positivity)
  change μ.real {z | |Z z|≤2*d} ≤ H*(2*d)+_ at stat
  rw [hd'] at stat
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  change μ.real {z | |Z z+E L z|≤radius L}<η
  change μ.real {z | d < |E L z|}<η/4 at hE
  linarith only [measure_le,stat,hE,ht,hη]

end CircleFiniteWidth.ReLUResonanceProbability
