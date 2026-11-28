module
public import ReLUUnboundedMarks
public import ReLUHeadlineMarks
import all ReLUUnboundedMarks
import all ReLUPhysicalMarks
import all ReLUAdaptiveMarks
import all ReLUMarkedConvergence
import all ReLUCutoff
import Mathlib.Tactic

/-! Fixed-mark pathwise convergence on a high-probability event gives L¹
convergence for the normalized empirical sum. The event may depend on the
entire sample, the flow selection, and the rate. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology
namespace CircleFiniteWidth.ReLUFluxTransfer
open ReLUExperiment ReLUTubeMeasure

abbrev PositiveSample (n : ℕ) := Sample (n+1)
abbrev Scores := (n : ℕ) → Fin (n+1) → PositiveSample n → ℝ

def mass {n : ℕ} (f : Fin (n+1) → PositiveSample n → ℝ) (z : PositiveSample n) :=
  (∑ j, f j z)/(((n+1:ℕ):ℝ)*physicalScale (n+1))

private theorem denom_pos (n : ℕ) : 0<((n+1:ℕ):ℝ)*physicalScale (n+1) := by unfold physicalScale;positivity

private theorem mark_meas (θ : ℝ) {n : ℕ} (j : Fin (n+1)) : Measurable (fun z : PositiveSample n => mark θ z j) :=
  (measurable_fst.prodMk (measurable_snd.div_const (physicalScale (n+1)))).comp
    ((faceChart θ).measurable.comp (measurable_pi_apply j))

theorem mass_statistic (θ : ℝ) (F : Marks → ℝ) (n : ℕ) (z : PositiveSample n) :
    mass (fun j z => F (mark θ z j)) z=statistic θ F z := by
  unfold mass statistic;ring

theorem mass_integrable (n : ℕ) {f : Fin (n+1) → PositiveSample n → ℝ} (hi : ∀ j, Integrable (f j) (law (n+1))) :
    Integrable (mass f) (law (n+1)) := (integrable_finsetSum _ fun j _ => hi j).div_const _

/-- A useful original form takes an absolute per-pair error as d. The good
event controls only the stability estimate; d is integrated over every seed. -/
theorem adaptive_abs_zero (θ : ℝ) (d : Scores) (md : ∀ n j, Measurable (d n j))
    (H : (n : ℕ) → Set (PositiveSample n)) (mh : ∀ n, MeasurableSet (H n))
    (rare : Tendsto (fun n => (law (n+1)).real (H n)ᶜ) atTop (𝓝 0))
    (B : Marks → ℝ) (mb : Measurable B) (bi : Integrable B limitingMarks) (nn : ∀ p,0≤B p)
    (dom : ∀ᶠ n : ℕ in atTop, ∀ j z, |d n j z|≤B (mark θ z j))
    (stable : ∀ M : ℕ, ∀ᵐ p ∂limitingMarks, p∈compactSet M → ∀ η : ℝ, 0<η →
      ∀ᶠ n : ℕ in atTop, ∀ j z, z∈H n → mark θ z j=p → |d n j z|≤η) :
    Tendsto (fun n => ∫ z, mass (fun j x => |d n j x|) z ∂law (n+1)) atTop (𝓝 0) := by
  classical
  let valid (n : ℕ) := ∀ j z, |d n j z|≤B (mark θ z j)
  have forM (M : ℕ) :
      ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      (∫ z,mass (fun j x => |d n j x|) z ∂law (n+1)) ≤ ε + density 0*(∫ p in (cut B M)ᶜ,B p ∂limitingMarks) := by
    let S := cut B M
    have mS : MeasurableSet S := cut_measurable mb M
    let b := S.indicator B
    let tail := Sᶜ.indicator B
    have ib : Integrable b limitingMarks := bi.indicator mS
    have it : Integrable tail limitingMarks := bi.indicator mS.compl
    have bnn (p) : 0≤b p := indicator_nonneg (fun p _ => nn p) p
    have top (p) : |b p|≤(M:ℝ) := by
      rw [abs_of_nonneg (bnn _)]
      by_cases h : p∈S
      · rw [show b p=B p from indicator_of_mem h _]; exact h.2
      · simp [b,h]
    have i2 : Integrable (fun p => b p^2) limitingMarks := by
      simpa only [sq] using ib.bdd_mul (mb.indicator mS).aestronglyMeasurable (c:=(M:ℝ)) (ae_of_all _ top)
    let k : Scores := fun n j z => if valid n ∧ z∈H n ∧ mark θ z j∈S then |d n j z| else 0
    have mk (n) (j) : Measurable (k n j) := by
      apply Measurable.ite _ (md n j).abs measurable_const
      by_cases v : valid n
      · simp only [v,true_and]
        exact (mh n).inter (mS.preimage (mark_meas θ j))
      · simp [v]
    have cap (n j z) : |k n j z|≤b (mark θ z j) := by
      unfold k;split
      next h => rw [abs_abs,show b (mark θ z j)=B (mark θ z j) from indicator_of_mem h.2.2 _];exact h.1 j z
      next => rw [abs_zero];exact bnn _
    have cn := adaptive_limit θ k mk M (fun n j z => (cap n j z).trans ((le_abs_self _).trans (top _)))
      b ib cap (by
        filter_upwards [stable M] with p hp
        intro η hη
        by_cases pS : p∈S
        · filter_upwards [hp pS.1 η hη] with n all j z eq
          unfold k
          split
          next h => rw [abs_abs];exact all j z h.2.1 eq
          next => simpa using hη.le
        · exact Eventually.of_forall fun n j z eq => by simp [k,eq,pS,hη.le])
    have badlim : Tendsto (fun n => ∫ z in (H n)ᶜ, |statistic θ b z| ∂law (n+1)) atTop (𝓝 0) := by
      let G : (L : ℕ) → Set (Sample L) := fun L => match L with
        | 0 => ∅ | n+1 => (H n)ᶜ
      have rareG : Tendsto (fun L => (law L).real (G L)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).1 rare
      exact (discarded_marks θ b (mb.indicator mS) M top ib i2 G rareG).comp (tendsto_add_atTop_nat 1)
    intro ε hε
    have ss := (cn.add badlim).eventually_le_const (show 0+0<ε by linarith)
    filter_upwards [ss,dom] with n small v
    have nm : 0<n+1 := Nat.succ_pos _
    have idom (j) : Integrable (fun z => |d n j z|) (law (n+1)) :=
      (input_integrable (θ:=θ) mb bi nm j).mono' (md n j).abs.aestronglyMeasurable
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs,abs_abs] using v j z)
    have ik (j) : Integrable (k n j) (law (n+1)) := (integrable_const (M:ℝ)).mono' (mk n j).aestronglyMeasurable
      (ae_of_all _ fun z => (cap n j z).trans ((le_abs_self _).trans (top _)))
    have drop := (statistic_integrable (θ:=θ) (mb.indicator mS) ib nm).abs.indicator (mh n).compl
    have taili := statistic_integrable (θ:=θ) (mb.indicator mS.compl) it nm
    have point (z : PositiveSample n) : mass (fun j x => |d n j x|) z ≤
        mass (k n) z+(H n)ᶜ.indicator (fun x => |statistic θ b x|) z + statistic θ tail z := by
      have posstat : 0 ≤ statistic θ b z := mul_nonneg (inv_nonneg.mpr (denom_pos n).le) (Finset.sum_nonneg (fun _ _ => bnn _))
      have merge (a b c : Fin (n+1) → ℝ) :
          (∑ j, a j)/(((n+1:ℕ):ℝ)*physicalScale (n+1))+(∑ j,b j)/(((n+1:ℕ):ℝ)*physicalScale (n+1))+
              (∑ j,c j)/(((n+1:ℕ):ℝ)*physicalScale (n+1)) =
            (∑ j,(a j+b j+c j))/(((n+1:ℕ):ℝ)*physicalScale (n+1)) := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib];ring
      let bad (j : Fin (n+1)) : ℝ := if z∈H n then (0:ℝ) else b (mark θ z j)
      have badEq : (H n)ᶜ.indicator (fun x => |statistic θ b x|) z = (∑ j,bad j)/(((n+1:ℕ):ℝ)*physicalScale (n+1)) := by
        by_cases hz : z∈H n
        · simp [hz,bad]
        · simp only [mem_compl_iff,hz,not_false_eq_true,indicator_of_mem,abs_of_nonneg posstat,bad,ite_false]
          unfold statistic;ring
      rw [badEq,←mass_statistic θ tail n]
      unfold mass
      rw [merge]
      apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j _ => ?_)) (denom_pos n).le
      have vv : valid n := v
      by_cases hz : z∈H n <;> by_cases hm : mark θ z j∈S <;>
        simp [k,vv,hz,hm,bad,b,tail] <;> exact v j z
    have bound := integral_mono (mass_integrable n idom) (((mass_integrable n ik).add drop).add taili) point
    let D := (H n)ᶜ.indicator (fun x => |statistic θ b x|)
    have I1 : (∫ x, mass (k n) x+D x ∂law (n+1)) = (∫ x,mass (k n) x ∂law (n+1))+
        ∫ x in (H n)ᶜ,|statistic θ b x| ∂law (n+1) :=
      (integral_add (mass_integrable n ik) (show Integrable D (law (n+1)) from drop)).trans (by unfold D;rw [integral_indicator (mh n).compl])
    have I2 : (∫ x, mass (k n) x+D x+statistic θ tail x ∂law (n+1)) = _ :=
      integral_add (f:=fun x => mass (k n) x+D x) ((mass_integrable n ik).add drop) taili
    change _ ≤ ∫ x, mass (k n) x+D x+statistic θ tail x ∂law (n+1) at bound
    rw [I2,I1] at bound
    have bt := statistic_bound θ (mb.indicator mS.compl) it (fun p => indicator_nonneg (fun p _ => nn p) p) nm
    rw [integral_indicator mS.compl] at bt
    exact bound.trans (add_le_add small bt)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have rt := (discarded_zero mb bi nn).const_mul (density 0)
  rw [mul_zero] at rt
  obtain ⟨M,hM⟩ := (rt.eventually_lt_const (half_pos hε)).exists
  filter_upwards [forM M (ε/2) (half_pos hε)] with n h
  have pos : 0 ≤ ∫ z,mass (fun j x => |d n j x|) z ∂law (n+1) := integral_nonneg (fun z => div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (denom_pos n).le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg pos]
  linarith

theorem canonical_mean (θ : ℝ) {F : Marks → ℝ} (mf : Measurable F) (fi : Integrable F limitingMarks) :
    Tendsto (fun n : ℕ => ∫ z,statistic θ F z ∂law (n+1)) atTop (𝓝 (density 0*∫ p,F p ∂limitingMarks)) := by
  let e := fun n => physicalScale (n+1)
  have ez : Tendsto e atTop (𝓝 0) := scale_limits.2.1.comp (tendsto_add_atTop_nat 1)
  have m (n : ℕ) : Measurable (fun p : Marks => density (e n*p.2)*F p) :=
    (density_continuous.measurable.comp (measurable_snd.const_mul _)).mul mf
  have lim := tendsto_integral_of_dominated_convergence (fun p : Marks => density 0*|F p|)
    (fun n => (m n).aestronglyMeasurable) (fi.abs.const_mul _) (fun n => ae_of_all _ fun p => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg ..)]
      exact mul_le_mul_of_nonneg_right (density_le _) (abs_nonneg _))
    (f:=fun p => density 0*F p) (ae_of_all _ fun p =>
      ((density_continuous.tendsto 0).comp (by simpa using ez.mul_const p.2)).mul_const (F p))
  rw [integral_const_mul] at lim
  exact lim.congr (fun n => (statistic_mean_general θ mf fi (Nat.succ_pos n)).symm)

/-- The signed integrated physical score and its L¹ comparison to the
canonical empirical score. No independence of the exceptional event
and the network selection is used. -/
theorem score_transfer (θ : ℝ) (A : Scores) (mA : ∀ n j, Measurable (A n j))
    (F : Marks → ℝ) (mF : Measurable F) (iF : Integrable F limitingMarks)
    (H : (n : ℕ) → Set (PositiveSample n)) (mH : ∀ n, MeasurableSet (H n))
    (rare : Tendsto (fun n => (law (n+1)).real (H n)ᶜ) atTop (𝓝 0))
    (B : Marks → ℝ) (mb : Measurable B) (bi : Integrable B limitingMarks) (nn : ∀ p,0≤B p)
    (dom : ∀ᶠ n : ℕ in atTop, ∀ j z, |A n j z|≤B (mark θ z j))
    (stable : ∀ M : ℕ, ∀ᵐ p ∂limitingMarks, p∈compactSet M → ∀ η : ℝ, 0<η →
      ∀ᶠ n : ℕ in atTop, ∀ j z, z∈H n → mark θ z j=p → |A n j z-F p|≤η) :
    Tendsto (fun n : ℕ => ∫ z, |mass (A n) z-statistic θ F z| ∂law (n+1)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ z,mass (A n) z ∂law (n+1)) atTop (𝓝 (density 0*∫ p,F p ∂limitingMarks)) := by
  let d : Scores := fun n j z => A n j z-F (mark θ z j)
  have iA (n : ℕ) (h : ∀ j z, |A n j z|≤B (mark θ z j)) (j) : Integrable (A n j) (law (n+1)) :=
    (input_integrable (θ:=θ) mb bi (Nat.succ_pos n) j).mono' (mA n j).aestronglyMeasurable (ae_of_all _ (h j))
  have lim := adaptive_abs_zero θ d (fun n j => (mA n j).sub (mF.comp (mark_meas θ j))) H mH rare
    (fun p => B p+|F p|) (mb.add mF.abs) (bi.add iF.abs) (fun p => add_nonneg (nn _) (abs_nonneg _))
    (dom.mono fun _ h j z => (abs_sub _ _).trans (add_le_add (h j z) le_rfl))
    (fun M => (stable M).mono fun p hp hm η hη => (hp hm η hη).mono fun n hn j z hz eq => by simp only [d,eq];exact hn j z hz eq)
  have L1 : Tendsto (fun n : ℕ => ∫ z, |mass (A n) z-statistic θ F z| ∂law (n+1)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ lim
    filter_upwards [dom] with n h
    have id (j) : Integrable (fun z => |d n j z|) (law (n+1)) := ((iA n h j).sub (input_integrable mF iF (Nat.succ_pos n) j)).abs
    apply integral_mono (((mass_integrable n (iA n h)).sub (statistic_integrable mF iF (Nat.succ_pos n))).abs) (mass_integrable n id)
    intro z
    change |mass (A n) z-statistic θ F z|≤_
    rw [←mass_statistic θ F n]
    unfold mass
    rw [←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_pos (denom_pos n)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (denom_pos n).le
  refine ⟨L1,?_⟩
  have mean := canonical_mean θ mF iF
  have bridge : Tendsto (fun n : ℕ => (∫ z,mass (A n) z ∂law (n+1)) -
      ∫ z,statistic θ F z ∂law (n+1)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ L1
    filter_upwards [dom] with n h
    rw [←integral_sub (mass_integrable n (iA n h)) (statistic_integrable mF iF (Nat.succ_pos n))]
    exact norm_integral_le_integral_norm _
  have add := bridge.add mean
  rw [zero_add] at add
  exact add.congr (fun n => by ring)

end CircleFiniteWidth.ReLUFluxTransfer
