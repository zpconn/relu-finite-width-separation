module
public import SmoothBias
public import SmoothGoodDynamics
public import SmoothMean
import all SmoothStaticTaylor
import all SmoothStaticAtom
import all SmoothCoercivity
import all SmoothProblem
import all SmoothBias
import Mathlib.Tactic

/-! Unconditional (un-normalized) signed integral over the common coercive
Gaussian event. Both dynamical errors use the same seed's full empirical
interpolant. Its centered linear fluctuation is integrated separately. -/
public section
noncomputable section
open Filter MeasureTheory Real Set MirrorParity CircleTangentDrift
open CircleSmoothStatic CircleFiniteWidth.SmoothStaticAtom CircleFiniteWidth.SmoothGoodDynamics
open CircleFiniteWidth.SmoothCoercivity CircleFiniteWidth.SmoothBias CircleFiniteWidth.MirroredMoments
open scoped Topology NNReal
namespace CircleFiniteWidth.SmoothGoodMean

/-- A one-rate estimate, uniform in the flow selection and the horizon.
The integrability conclusion is restricted to the good event even at the
literal endpoint. -/
theorem one_rate {N : ℕ} {M : Model} (hN : 0<N) (D : ℝ≥0) (hD : 1≤(D:ℝ))
    (hj : jets M D) (lam : ℝ) (hl : 0<lam) (gap : PopulationGap N M lam) (y : Fin N → ℝ)
    (q : Bool) {lossMass : ℝ} (hMass : 0≤lossMass) :
    ∃ H : ℝ, 0≤H ∧ ∀ᶠ L : ℕ in atTop, ∀ (R : ℕ) (G : Set (Sample L)),
      MeasurableSet G → (samples gaussianParam L).real Gᶜ ≤ lossMass/L →
      (∀ z∈G, SmoothBootstrap.TrainsOn R rate (training M z) y lam z) →
      ∀ P Q : Branch L, Physical M y P Q → ∀ t : Option ℝ, admissible t →
      IntegrableOn (fun z => observed M P Q z q t) G (samples gaussianParam L) ∧
      |∫ z in G, observed M P Q z q t - observable (rmsCoordinates y) t
        (populationAtom N M (rate q)) ∂samples gaussianParam L| ≤ H/(2*L) := by
  let a := atom N M (rate q)
  let yc := rmsCoordinates y
  have growth := growth_of_jets hj
  have ha : MemLp a 2 gaussianParam := atom_L2 growth (rate q)
  have hk : 0 < lam/4 := by positivity
  have kpop : CircleSmoothStatic.Coercive (lam/4) (∫ p, a p ∂gaussianParam).1 := by
    intro v
    apply le_trans _ (gap q v)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  obtain ⟨J,hJ,hstatic⟩ := expected_static_on_good gaussianParam ha hk kpop yc lossMass hMass
  obtain ⟨B,hB,hdyn⟩ := comparison_on_trainsOn hN rate q D hD hj y lam hl
  let moment8 := ∫ p, weight p^8 ∂gaussianParam
  have h8 : 0 ≤ moment8 := integral_nonneg fun _ => by positivity
  refine ⟨2*B*moment8+2*J,by positivity,?_⟩
  filter_upwards [hdyn, eventually_gt_atTop (0:ℕ)] with L compare hL
  intro R G mg bad trains P Q phys t ht
  let μ := samples gaussianParam L
  let E := fun z : Sample L => observable yc t (empiricalAtom N M (rate q) z)
  let c := observable yc t (populationAtom N M (rate q))
  let Y := fun z : Sample L => observed M P Q z q t
  have g0 (z) (hz : z∈G) : CircleSmoothStatic.Coercive (lam/4) (empiricalAtom N M (rate q) z).1 := by
    have paths := phys.paths q z
    have eq := empirical_initial_operators (N:=N) hL growth (rate q) z (P q z) (Q q z)
      paths.positive_init paths.negative_init
    have hg := Path_gap phys (trains z hz) q (le_refl (0:ℝ))
    rw [← eq]
    exact hg
  have hE : IntegrableOn (fun z => E z-c) G μ :=
    integrable_static_on_good gaussianParam ha hk kpop yc mg g0 ht
  have est : |∫ z in G, E z-c ∂μ| ≤ J/L := hstatic L hL G mg bad g0 t ht
  have cert (z) (hz : z∈G) := compare R (phys.paths q z) (trains z hz)
  have endval (z) (hz : z∈G) :
      limUnder atTop (readout M z (P q z) (Q q z)) = endpoint M z (P q z) (Q q z) :=
    (cert z hz).1.limUnder_eq
  have bound (z) (hz : z∈G) : |Y z-E z| ≤ B/(2*L)*((1+moment 2 z)*moment 4 z) := by
    have hh := (cert z hz).2 t ht
    have iden : observed M P Q z q t = t.elim (endpoint M z (P q z) (Q q z))
        (readout M z (P q z) (Q q z)) := by
      cases t with
      | none => exact endval z hz
      | some _ => rfl
    dsimp only [Y,E,yc]
    rw [iden]
    exact hh.trans_eq (by ring)
  have ym : AEStronglyMeasurable Y (μ.restrict G) := by
    cases t with
    | some T => exact (phys.measurable_readout q ht).aestronglyMeasurable
    | none =>
      apply SmoothMean.restricted_endpoint_measurable mg (Y := fun n z =>
        readout M z (P q z) (Q q z) n) (fun n => phys.measurable_readout q (Nat.cast_nonneg n))
      intro z hz
      simpa only [Y, observed, endval z hz, Function.comp_def] using (cert z hz).1.comp tendsto_natCast_atTop_atTop
  have em : AEStronglyMeasurable E (μ.restrict G) := by
    have h := hE.aestronglyMeasurable.add (aestronglyMeasurable_const (b:=c))
    simpa only [Pi.add_def,sub_add_cancel] using h
  have hp : 0 < 2*(L:ℝ) := by exact mul_pos (by norm_num) (by exact_mod_cast hL)
  have di := SmoothMean.dynamic_integrable hL mg hp hB (ym.sub em) bound
  have de := expected_drift hL mg hB hp bound
  apply SmoothMean.single_copy di hE de
  exact est.trans_eq (by ring)

/-- The retained mass, its common two-rate event, and the signed contrast
error apply to every physical choice of the two mirrored flows. -/
theorem good_mean {N : ℕ} {M : Model} (hN : 0<N) (D : ℝ≥0) (hD : 1≤(D:ℝ))
    (hj : jets M D) (lam : ℝ) (hl : 0<lam) (gap : PopulationGap N M lam) (y : Fin N → ℝ) :
    ∃ b H : ℝ, 0<b ∧ 0≤H ∧ ∀ᶠ L : ℕ in atTop, ∃ (R : ℕ) (G : Set (Sample L)),
      MeasurableSet G ∧ (samples gaussianParam L).real Gᶜ ≤
        2*(Fintype.card (Entry N):ℝ)*exp (-b*(L:ℝ)) ∧
      1/2 ≤ (samples gaussianParam L).real G ∧
      (∀ z∈G, SmoothBootstrap.TrainsOn R rate (training M z) y lam z) ∧
      ∀ P Q : Branch L, Physical M y P Q → ∀ t : Option ℝ, admissible t →
        IntegrableOn (contrast N M P Q t) G (samples gaussianParam L) ∧
        |∫ z in G, contrast N M P Q t z-reference M y t ∂samples gaussianParam L| ≤ H/(2*L) := by
  let K := 2*(Fintype.card (Entry N):ℝ)
  have hK : 0≤K := by dsimp [K]; positivity
  obtain ⟨R,b,hb,events⟩ := eventual_good hN hD hj hl gap y
  have hm : 0 ≤ K/b := div_nonneg hK hb.le
  choose H pos control using fun q => one_rate hN D hD hj lam hl gap y q hm
  refine ⟨b,(N:ℝ)^2*(H false+H true),hb,mul_nonneg (sq_nonneg _) (add_nonneg (pos _) (pos _)),?_⟩
  have large : ∀ᶠ L : ℕ in atTop, 2*(K/b) ≤ (L:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [events,control false,control true,large,eventually_gt_atTop (0:ℕ)] with L init cs cf lg hL
  obtain ⟨G,mg,bad,trains⟩ := init
  have mass := SmoothMean.good_mass mg hK hb (show 0<(L:ℝ) by exact_mod_cast hL) lg bad
  refine ⟨R,G,mg,bad,mass.1,trains,?_⟩
  intro P Q phys t ht
  have copy (q : Bool) :
      IntegrableOn (fun z => observed M P Q z q t) G (samples gaussianParam L) ∧
      |∫ z in G, observed M P Q z q t-observable (rmsCoordinates y) t
        (populationAtom N M (rate q)) ∂samples gaussianParam L| ≤ H q/(2*L) := by
    cases q
    · exact cs R G mg mass.2 trains P Q phys t ht
    · exact cf R G mg mass.2 trains P Q phys t ht
  exact ⟨((copy false).1.sub (copy true).1).const_mul _,SmoothMean.two_copies N
    (fun q z => observed M P Q z q t) _ _ (fun q => (copy q).1) (fun q => (copy q).2)⟩

end CircleFiniteWidth.SmoothGoodMean
