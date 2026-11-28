module
public import ReLUMirroredLocalization
public import CircleMeanDynamics
import all CircleMeanDynamics
import all CircleFlowPath
import all ReLULocalization
import all ReLUMirroredLocalization
import all StrataPalette
import all StrataEndpointAudit
import all SmoothReadout
import all SmoothEnergy
import all SmoothStaticAtom
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! Exact compensated angular readout for a physical, live, mirrored ReLU flow.
The joint radial and grid derivative identities hold for every gate representing
the actual velocity, including a fractional gate during sliding. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory CircleFlowPath CircleTangentDrift CircleMeanDynamics
open scoped Topology
namespace CircleFiniteWidth.ReLUProjectedDrift
open ReLUExperiment ReLULocalization ReLUMirroredLocalization
variable {N m : ℕ}

def CompatibleAt (y : Fin N → ℝ) (τ : ℝ) (z : ℝ → State m) (t : ℝ)
    (g : Fin N → Fin m → ℝ) : Prop :=
  gridGates (z t) g ∧ curveVelocity z t =
    velocity τ (fun i => row (1/sqrt m) (z t) (circleInput N i) (g i))
      (residual (circleInput N) y (1/sqrt m) (z t))

def Represents (y : Fin N → ℝ) (τ : ℝ) (z : ℝ → State m) (g : ℝ → Fin N → Fin m → ℝ) :=
  ∀ᵐ t : ℝ, 0 < t → CompatibleAt y τ z t (g t)

/-- No measurable choice is needed for the scalar integrand: all representing
gates produce almost everywhere the derivative of the same AC observable. -/
theorem exists_representative {y : Fin N → ℝ} {τ : ℝ} {z : ℝ → State m}
    (F : ∀ T : ℝ, 0≤T → IsFlow (circleInput N) y (1/sqrt m) τ T z) :
    ∃ g, Represents y τ z g := by
  classical
  let g (t : ℝ) := if h : ∃ f, CompatibleAt y τ z t f then h.choose else 0
  refine ⟨g,?_⟩
  have allN := ae_all_iff.mpr (fun n : ℕ => ae_residual_eq (F n (Nat.cast_nonneg n)))
  filter_upwards [allN] with t hp ht
  obtain ⟨n,hn⟩ := exists_nat_ge t
  obtain ⟨f,ha,hv,_⟩ := hp n (by rw [uIcc_of_le (Nat.cast_nonneg n)]; exact ⟨ht.le,hn⟩)
  have ex : ∃ f, CompatibleAt y τ z t f := ⟨f,ha,hv⟩
  simpa only [g,dite_eq_left ex] using ex.choose_spec

theorem joint_derivative {y : Fin N → ℝ} {z : ℝ → State m} {τ T : ℝ} (hm : 0 < m)
    (F : IsFlow (circleInput N) y (1/sqrt m) τ T z) :
    ∀ᵐ t : ℝ, t∈uIcc 0 T → ∀ g, CompatibleAt y τ z t g →
      HasDerivAt (fun s => gridR y (z s)) (-(gramOp (gridGram τ (z t) g) (gridR y (z t)))) t ∧
      HasDerivAt (fun s => CircleFlowMoments.mean (z s))
        (-(rowOp (populationRow τ (z t) g) (gridR y (z t)))) t := by
  have hr := ae_all_iff.mpr (fun j : Fin m => (feature_ac F.ac j).ae_differentiableAt)
  have hd := ae_all_iff.mpr (fun p : Coord m => (F.ac p).ae_differentiableAt)
  have hf := ae_all_iff.mpr (fun i : Fin N => ae_all_iff.mpr (fun j : Fin m =>
    (CircleFlowPath.acfeature F.ac j (circleInput N i)).ae_differentiableAt))
  filter_upwards [hr,hd,hf] with t hreg hdz hft ht g cg
  obtain ⟨hg,vel⟩ := cg
  have hp (p : Coord m) : HasDerivAt (fun s => z s p) (curveVelocity z t p) t := (hdz p ht).hasDerivAt
  constructor
  · have each (i : Fin N) : HasDerivAt (fun s => residual (circleInput N) y (1/sqrt m) (z s) i)
        (pair (row (1/sqrt m) (z t) (circleInput N i) (g i)) (curveVelocity z t)) t :=
      (output_deriv hp (fun j => hft i j ht) (g i) (hg i)).sub_const _
    simp_rw [vel,velocity_contraction] at each
    apply (rms_deriv each).congr_deriv
    ext i
    rw [PiLp.neg_apply,gramOp_apply]
    change (-(∑ j, _ * _)/N)/sqrt N = -((∑ j, _ * (_/sqrt N))/N)
    simp only [gridGram, ← mul_div_assoc, ← Finset.sum_div]
    ring
  · have dh := (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
        (hp (j,0)).mul (feature_deriv hp j (hreg j ht)))).const_mul (1/√(m:ℝ))
    simp_rw [mean_as_sum]
    apply dh.congr_deriv
    unfold gridR
    rw [← integrated_contraction hm (z t) g _ τ, ← vel, integrated_row]

abbrev RowOp (N : ℕ) := Grid N →L[ℝ] ℝ

def initialRow (τ : ℝ) (z : State m) : RowOp N := rowOp (populationRow τ z (startGates z))

def projection (τ : ℝ) (z : State m) : RowOp N :=
  (initialRow τ z).comp (initialOp τ z).inverse

def defect (y : Fin N → ℝ) (τ : ℝ) (z₀ z : State m) (g : Fin N → Fin m → ℝ) : ℝ :=
  (rowOp (populationRow τ z g) - initialRow (N:=N) τ z₀) (gridR y z) -
    projection (N:=N) τ z₀ ((gramOp (gridGram τ z g) - initialOp (N:=N) τ z₀) (gridR y z))

def compensated (y : Fin N → ℝ) (τ : ℝ) (z : ℝ → State m) (t : ℝ) :=
  CircleFlowMoments.mean (z t) - projection τ (z 0) (gridR y (z t))

theorem compensated_ac {y : Fin N → ℝ} {z : ℝ → State m} {τ T : ℝ}
    (F : IsFlow (circleInput N) y (1/sqrt m) τ T z) :
    AbsolutelyContinuousOnInterval (compensated y τ z) 0 T := by
  have ac : AbsolutelyContinuousOnInterval (fun t => CircleFlowMoments.mean (z t)) 0 T := by
    simp_rw [mean_as_sum]
    exact (CircleFlowPath.acsum Finset.univ _ (fun j _ => (F.ac (j,0)).fun_mul (feature_ac F.ac j))).const_mul _
  exact ac.fun_sub ((projection τ (z 0)).lipschitzWith.comp_absolutelyContinuousOnInterval (grid_ac F))

theorem defect_derivative {y : Fin N → ℝ} {z : ℝ → State m} {τ T : ℝ}
    (hm : 0 < m) (hT : 0≤T) (F : IsFlow (circleInput N) y (1/sqrt m) τ T z)
    (inv : (initialOp (N:=N) τ (z 0)).IsInvertible)
    {g : ℝ → Fin N → Fin m → ℝ} (hg : Represents y τ z g) :
    ∀ᵐ t : ℝ, t∈Ioc 0 T → deriv (compensated y τ z) t = -defect y τ (z 0) (z t) (g t) := by
  filter_upwards [joint_derivative hm F,hg] with t both rep ht
  obtain ⟨dr,dy⟩ := both (by rw [uIcc_of_le hT]; exact ⟨ht.1.le,ht.2⟩) _ (rep ht.1)
  let p := projection (N:=N) τ (z 0)
  have identity (v : Grid N) : p (initialOp τ (z 0) v) = initialRow τ (z 0) v := by
    change initialRow τ (z 0) ((initialOp τ (z 0)).inverse ((initialOp τ (z 0)) v))=_
    rw [inv.inverse_apply_eq.mpr rfl]
  have der := (dy.sub (p.hasFDerivAt.comp_hasDerivAt t dr)).deriv
  change deriv (compensated y τ z) t=_ at der
  rw [der]
  simp only [defect,sub_apply,map_neg,map_sub,←show p=projection τ (z 0) from rfl,identity]
  ring

theorem finite_subtraction {y : Fin N → ℝ} {z : ℝ → State m} {τ T : ℝ}
    (hm : 0 < m) (hT : 0≤T) (F : IsFlow (circleInput N) y (1/sqrt m) τ T z)
    (inv : (initialOp (N:=N) τ (z 0)).IsInvertible)
    {g : ℝ → Fin N → Fin m → ℝ} (hg : Represents y τ z g) :
    compensated y τ z T - compensated y τ z 0 = -∫ t in 0..T, defect y τ (z 0) (z t) (g t) := by
  rw [←(compensated_ac F).integral_deriv_eq_sub,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_ae
  simpa only [uIoc_of_le hT] using defect_derivative hm hT F inv hg

/-- The empirical static angular readout under exact interpolation. -/
def staticReadout (y : Fin N → ℝ) (τ : ℝ) (z : State m) : ℝ :=
  projection τ z (rmsCoordinates y)

theorem physical_initial {N L : ℕ} {y : Fin N → ℝ} {Z : Trajectories L} (P : Physical y Z)
    (q : Bool) (s : Sample L) :
    compensated y (SmoothBias.rate q) (Z q s) 0 = staticReadout y (SmoothBias.rate q) (initial s) := by
  have mz : CircleFlowMoments.mean (initial s)=0 := by
    rw [←CircleStrataEndpointAudit.live_radius_mean,CircleStrataPalette.circleReadout_live_interval]
    exact SmoothEnergy.mirror_circle_zero ((SmoothReadout.sampleEquiv L).symm s) (fun a => max a 0)
  have neg : rmsCoordinates (-y) = -rmsCoordinates y := by
    ext i
    change (-y i)/sqrt N= -(y i/sqrt N)
    ring
  simp only [compensated,P.initial,mz,mirror_gridR,neg,map_neg,sub_neg_eq_add,zero_add,staticReadout]

private theorem row_motion {N m : ℕ} (hn : 0 < N) (hm : 0 < m) {τ ρ : ℝ}
    (hτ : |τ|≤2) (hρ : 0≤ρ) {z₀ z : State m} (tube : Tube ρ z₀ z)
    (margin : ∀ i : Fin N, marginMass z₀ ρ (circleInput N i)≤16*ρ)
    {g : Fin N → Fin m → ℝ} (hg : gridGates z g) :
    ‖rowOp (populationRow τ z g) - initialRow (N:=N) τ z₀‖ ≤
      2*(|(4*ρ+2*ρ^2)*meanEnergy z₀| + |angularMargin z₀ ρ| + 16*ρ) := by
  rw [initialRow,←rowOp_sub]
  apply rowOp_norm hn (by positivity)
  intro i
  exact (angular_entry_drift hm (by norm_num : (1:ℝ)≤2) hτ hρ (grid_unit i) tube tube
    (hg i) (startGates_admissible z₀ i)).trans (by gcongr; exacts [le_abs_self _,le_abs_self _,margin i])

private theorem defect_bound (y : Fin N → ℝ) (τ : ℝ) (z₀ z : State m) (g : Fin N → Fin m → ℝ)
    {Q E : ℝ}
    (qcap : ‖rowOp (populationRow τ z g) - initialRow (N:=N) τ z₀‖ ≤ Q)
    (ecap : ‖gramOp (gridGram τ z g) - initialOp (N:=N) τ z₀‖ ≤ E) :
    |defect y τ z₀ z g| ≤ (Q+‖projection (N:=N) τ z₀‖*E)*‖gridR y z‖ := by
  let dQ := rowOp (populationRow τ z g) - initialRow (N:=N) τ z₀
  let dA := gramOp (gridGram τ z g) - initialOp (N:=N) τ z₀
  let p := projection (N:=N) τ z₀
  let r := gridR y z
  change |dQ r-p (dA r)|≤_
  rw [add_mul,mul_assoc]
  apply (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (dQ.le_opNorm r).trans (mul_le_mul_of_nonneg_right qcap (norm_nonneg _))
  · exact (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((dA.le_opNorm _).trans (mul_le_mul_of_nonneg_right ecap (norm_nonneg _))) (norm_nonneg p))

/-- The physical infinite-time subtraction on a localized seed. This is
an absolutely convergent Lebesgue integral and the endpoint is the actual
one-turn readout. The initial operator and row are from this same seed. -/
theorem endpoint_subtraction {N L : ℕ} [NeZero N] (hn : 3≤N) (ho : Odd N) (hL : 0<L)
    {y : Fin N → ℝ} {Z : Trajectories L} (P : Physical y Z)
    {s : Sample L} {u : ℝ} (seed : SeedBounds y s u) (small : radius y L ≤ 1)
    (budget : 2*u+112*radius y L ≤ contraction N) (q : Bool)
    {g : ℝ → Fin N → Fin (L+L) → ℝ} (hg : Represents y (SmoothBias.rate q) (Z q s) g) :
    let d := fun t => defect y (SmoothBias.rate q) (initial s) (Z q s t) (g t)
    IntegrableOn d (Ioi 0) ∧ endpoint Z q s - staticReadout y (SmoothBias.rate q) (initial s) =
      -∫ t in Ioi 0, d t := by
  intro d
  let z := Z q s
  let τ := SmoothBias.rate q
  let ρ := radius y L
  let c := contraction N
  let R := initialSize y
  have hn' : 0 < N := by omega
  have hm : 0 < L+L := by omega
  have hc : 0<c := contraction_pos hn'
  have hR : 0≤R := norm_nonneg _
  have hρ : 0≤ρ := div_nonneg (div_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one hR)) hc.le) (sqrt_nonneg _)
  have hτ : |τ|≤2 := by cases q <;> norm_num [τ,SmoothBias.rate]
  have spec := fun T (ht : 0≤T) => physical_localize hn ho hL P seed small budget q ht
  have init : z 0=initial s := P.initial q s
  have inv : (initialOp (N:=N) τ (z 0)).IsInvertible :=
    CircleSmoothStatic.Coercive.invertible
      ((spec 0 le_rfl).coercivity 0 ⟨le_rfl,le_rfl⟩ _ (startGates_admissible (z 0))) hc
  let Q := 2*(|(4*ρ+2*ρ^2)*meanEnergy (z 0)|+|angularMargin (z 0) ρ|+16*ρ)
  let K := Q+‖projection (N:=N) τ (z 0)‖*(112*ρ)
  have hK : 0≤K := by dsimp [K,Q]; positivity
  have derN := ae_all_iff.mpr (fun n : ℕ => defect_derivative hm (Nat.cast_nonneg n)
    (P.flow q s n (Nat.cast_nonneg n)) inv hg)
  have ed : d =ᵐ[volume.restrict (Ioi 0)] fun t => -deriv (compensated y τ z) t := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [derN] with t ds ht
    obtain ⟨n,hnn⟩ := exists_nat_ge t
    rw [ds n ⟨ht,hnn⟩,neg_neg]
    change defect y τ (initial s) (z t) (g t)=defect y τ (z 0) (z t) (g t)
    rw [init]
  have dmeas : AEStronglyMeasurable d (volume.restrict (Ioi 0)) :=
    (measurable_deriv (compensated y τ z)).neg.aestronglyMeasurable.congr ed.symm
  have Id : IntegrableOn d (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul (K*R)).mono' dmeas
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [hg] with t hrep ht
    have tt : t ∈ Icc 0 t := ⟨le_of_lt ht,le_rfl⟩
    have J := spec t tt.1
    have ad := (hrep ht).1
    have mm (i : Fin N) : marginMass (z 0) ρ (circleInput N i)≤16*ρ := init ▸ seed.margin i
    have rowcap := row_motion hn' hm hτ hρ (J.tube t tt) mm ad
    have cap := defect_bound y τ (z 0) (z t) (g t) rowcap (J.drift t tt _ ad)
    change |defect y τ (initial s) (z t) (g t)| ≤ (K*R)*exp (-c*t)
    rw [←init]
    apply cap.trans
    calc K*‖gridR y (z t)‖ ≤ K*(R*exp (-(c*t))) := mul_le_mul_of_nonneg_left (J.decay t tt) hK
         _ = _ := by rw [neg_mul];ring
  refine ⟨Id,?_⟩
  have et : Tendsto (fun t : ℝ => exp (-(c*t))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  have rz : Tendsto (fun t => gridR y (z t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => (spec t ht).decay t ⟨ht,le_rfl⟩)
    simpa using et.const_mul R
  obtain ⟨_,_,M⟩ := endpoint_control y hn' q
  have ml : Tendsto (fun t => CircleFlowMoments.mean (z t)) atTop (𝓝 (endpoint Z q s)) := by
    apply ((M L hL Z P).2 s).1.congr
    exact fun t => CircleStrataEndpointAudit.live_radius_mean (z t)
  have pr := ((projection (N:=N) τ (z 0)).continuous.tendsto 0).comp rz
  rw [map_zero] at pr
  have H : Tendsto (compensated y τ z) atTop (𝓝 (endpoint Z q s)) := by
    have hlim := ml.sub pr
    rw [sub_zero] at hlim
    exact hlim.congr (fun _ => rfl)
  have Lhs := H.sub_const (compensated y τ z 0)
  rw [physical_initial P q s] at Lhs
  apply tendsto_nhds_unique Lhs
  apply (intervalIntegral_tendsto_integral_Ioi (0:ℝ) Id (b:=id) tendsto_id).neg.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have f := finite_subtraction hm hT (P.flow q s T hT) inv hg
  rw [physical_initial P q s] at f
  simpa only [d,z,τ,id_eq,P.initial] using f.symm

end CircleFiniteWidth.ReLUProjectedDrift
