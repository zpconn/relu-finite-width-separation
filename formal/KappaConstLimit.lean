module
public import KappaPositive
public import KappaPathTrace
public import InwardSelection
public import FaceGeometry
public import NGridIdentification
import all CircleKernelIdentification
import all CircleSpectrum
import all CircleGridSpectrum
import all KappaPathTrace
import all KappaPositive
import all ClarkeKink
import all InwardSelection
import all KappaGateEnvelope
import all KappaLargeGrid
import Mathlib.Tactic

/-! The constant target has an exactly solvable sliding face. Its paired
coefficient converges without grid-size rescaling, while its ratio to grid
size vanishes. All integrals below use the actual fractional Clarke gates. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
open CircleKappa CircleKink CircleKappaGate CircleKappaLargeGrid CircleInwardSelection
namespace CircleConstKappa

/-- Literal physical grid size, as opposed to the predecessor alias parameter N−1. -/
def single (N : ℕ) (τ : ℝ) : ℝ :=
  constantCoeff τ (CircleSpectrum.k0 τ / CircleFiniteMesh.rate0 N τ) (CircleFiniteMesh.rate0 N τ)

def paired (N : ℕ) := single N 2-single N (1/2)

theorem rate_identification {j : ℕ} (hn : 3≤j+1) (ho : Odd (j+1)) {τ : ℝ}
    (ht : 0≤τ) (ht' : τ≤2) : CircleFiniteMesh.rate0 (j+1) τ=gridRate τ j := by
  rw [CircleFiniteMesh.rate0_alias (by omega) ht ht']
  change CircleGridSpectrum.aliasValue (CircleGridSpectrum.tangentCoeff τ) (0:ZMod (j+1))=_
  rw [CircleGridSpectrum.constant_alias_eq hn ho τ ht ht',gridRate,CircleSpectrum.U_eq_alias_sum]
  push_cast
  rfl

/-- Summing over active neighbours and adding half the self term gives zero
centered normal velocity, at either tangent orientation and at every node. -/
theorem ambient_zero {k : ℕ} (hk : 0<k) (x A : ℝ) (d : Bool) :
    CircleFaceGeometry.ambient k (π/(2*(k:ℝ)+1)) x A 0 d=0 := by
  have h : 2 < 2*(k:ℝ)+1 := by
    have : (1:ℝ)≤k := by exact_mod_cast hk
    linarith
  have hp : 0 < π/(2*(k:ℝ)+1) := by positivity
  have hu : π/(2*(k:ℝ)+1) < π/2 := div_lt_div_of_pos_left pi_pos (by norm_num) h
  rw [CircleFaceGeometry.ambient_eq hp hu (by field_simp) x A 0 d,zero_mul,zero_div]

/-- In the convention r=f−y the population constant-label residual starts at
minus one. Its scalar entry solves the sampled kernel ODE at every grid node. -/
theorem grid_residual {N : ℕ} [NeZero N] (hn : 0<N) {τ : ℝ} (ht : 0≤τ) (hu : τ≤2) (i : Fin N) (t : ℝ) :
    let a := CircleFiniteMesh.rate0 N τ
    HasDerivAt (fun u => -decay a u)
       (-((∑ j, CircleGridSpectrum.sampledMatrix τ i j*(-decay a t))/(N:ℝ))) t := by
  let a := CircleFiniteMesh.rate0 N τ
  have symm (j : Fin N) : CircleGridSpectrum.sampledMatrix τ i j=CircleGridSpectrum.sampledMatrix τ j i := by
    rw [CircleGridSpectrum.sampledMatrix_cartesian,CircleGridSpectrum.sampledMatrix_cartesian,
      CircleKernelIdentification.cartesian_kernel_isotropic,CircleKernelIdentification.cartesian_kernel_isotropic,abs_sub_comm]
  have hsum := CircleGridSpectrum.sampled_column τ ht hu i
  have hz := CircleFiniteMesh.rate0_alias hn ht hu
  simp only [CircleKappaSpectrumLimit.aliasRate,Int.cast_zero] at hz
  have col : (∑ j, CircleGridSpectrum.sampledMatrix τ i j)/(N:ℝ)=a := by
    simp_rw [symm]
    exact hsum.trans hz.symm
  have d := (((hasDerivAt_id t).const_mul (-a)).exp).neg
  change HasDerivAt (fun u => -decay a u) _ t
  convert d using 1
  · rfl
  · rw [←Finset.sum_mul]
    change -((∑ j, CircleGridSpectrum.sampledMatrix τ i j)*(-decay a t)/(N:ℝ))=_
    rw [show (∑ j, CircleGridSpectrum.sampledMatrix τ i j)*(-decay a t)/(N:ℝ)=a*(-decay a t) by
      rw [←col];ring]
    unfold decay
    simp only [id_eq]
    ring

theorem single_eq_alias {j : ℕ} (hn : 3≤j+1) (ho : Odd (j+1)) {τ : ℝ}
    (ht : 0≤τ) (hu : τ≤2) : single (j+1) τ=gridConstantCoeff τ j := by
  rw [single,rate_identification hn ho ht hu]
  rfl

theorem paired_pos {N : ℕ} (hn : 3≤N) (ho : Odd N) : 0<paired N := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  unfold paired
  rw [single_eq_alias hn ho (by norm_num) (by norm_num),single_eq_alias hn ho (by norm_num) (by norm_num)]
  exact constant_target_paired_pos j

/-- For the natural sliding representative the linear defect vanishes, and
the squared-gate defect is strictly negative at every positive physical time. -/
theorem constant_defects {N a t : ℝ} (hN : 0<N) (ha : 0<a) (ht : 0<t) :
    let Q := constantClock N a t
    moment (Q/2) (Q/2) (1/2) 0 = 0 ∧
    moment (Q/2) (Q/2) (1/2) 1 = -Q/4 ∧ moment (Q/2) (Q/2) (1/2) 1 < 0 := by
  have e : exp (-(a*t)) < 1 := exp_lt_one_iff.mpr (by nlinarith [mul_pos ha ht])
  have hq : 0<constantClock N a t := div_pos (sub_pos.mpr e) (mul_pos hN ha)
  have h := constant_moments hq.le
  exact ⟨h.1,h.2,h.2.trans_lt (by linarith)⟩

private theorem capture_moment {p m : ℝ→ℝ} {L R g : ℝ}
    (hz : ∀ᵐ z : ℝ, p z=initialGate z ∧ m z=contactGate L R g z) (k : ℕ) :
    D (k+1) p m=moment L R g k := by
  unfold D moment
  apply integral_congr_ae
  filter_upwards [hz] with z h
  rw [traceDensity,h.1,h.2]
  unfold initGate initialGate
  split
  · simp
    ring
  · simp

/-- Opposite strict signs persist forever. Arbitrary actual paths have the
same two moments for almost every time; individual gate representatives are
allowed to differ at isolated instants. -/
theorem path_defects {N a b : ℝ} (hN : 0<N) (ha : 0<a) (f : PathFamily N a b 0 0) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), D 1 (f.gp t) (f.gm t)=0 ∧
      D 2 (f.gp t) (f.gm t)= -constantClock N a t/4 ∧ D 2 (f.gp t) (f.gm t)<0 := by
  let L := fun t => constantClock N a t/2
  let v := fun t => constantResidual N a t/2
  have ls (t : ℝ) : leftV N a b 0 0 t = -v t := by
    simp [leftV,selfVelocity,constantResidual,decay,v,neg_mul]
  have rs (t : ℝ) : rightV N a b 0 0 t = v t := by
    simp [rightV,selfVelocity,constantResidual,decay,v,neg_mul]
  have dL (t : ℝ) : HasDerivAt L (v t) t := (constantClock_deriv hN ha t).div_const 2
  have zl : L 0=0 := by simp [L,constantClock]
  have cl : ContDiff ℝ 1 L := by unfold L constantClock; fun_prop
  have mv : Measurable v := by unfold v constantResidual;fun_prop
  have vp (t : ℝ) : 0 < v t := div_pos (div_pos (exp_pos _) hN) (by norm_num)
  have loc (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) n), ∀ᵐ z : ℝ,
      f.gp t z=initialGate z ∧ f.gm t z=contactGate (L t) (L t) (1/2) z := by
    have rep : Ensemble n (fun t => -v t) (fun t => - -v t) f.gp :=
      ⟨f.xp,f.xp0,fun z t ht => (f.pos z).ac 0 t le_rfl ht.1,fun z => by
        simpa only [show leftV N a b 0 0=fun t => -v t from funext ls,
          show rightV N a b 0 0=v from funext rs,neg_neg] using
          (f.pos z).ode 0 n le_rfl (Nat.cast_nonneg n),f.gp_meas.comp measurable_swap⟩
    have att : Ensemble n v (fun t => -v t) f.gm :=
      ⟨f.xm,f.xm0,fun z t ht => (f.neg z).ac 0 t le_rfl ht.1,fun z => by
        simpa only [show leftV N a b 0 0=fun t => -v t from funext ls,
          show rightV N a b 0 0=v from funext rs,neg_neg] using
          (f.neg z).ode 0 n le_rfl (Nat.cast_nonneg n),f.gm_meas.comp measurable_swap⟩
    have h := paired_gates rep att zl zl cl cl mv mv.neg dL (by simpa only [neg_neg] using dL)
      (fun t _ => ⟨vp t,neg_neg_of_pos (vp t)⟩)
    simpa only [half_gate (vp _)] using h
  have alln : ∀ᵐ t : ℝ, ∀ n : ℕ, t∈Ioc (0:ℝ) n → ∀ᵐ z : ℝ,
      f.gp t z=initialGate z ∧ f.gm t z=contactGate (L t) (L t) (1/2) z :=
    ae_all_iff.2 fun n => (ae_restrict_iff' measurableSet_Ioc).1 (loc n)
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards [alln] with t h ht
  obtain ⟨n,hn⟩ := exists_nat_ge t
  have gates := h n ⟨ht,hn⟩
  have m₁ := capture_moment gates 0
  have m₂ := capture_moment gates 1
  have s := constant_defects hN ha ht
  exact ⟨m₁.trans s.1,m₂.trans s.2.1,m₂.trans_lt s.2.2⟩

/-- Explicit actual characteristics exist, including the two choices at the
initial zero mark. The inward branch stops at zero and takes gate one half,
and the outward branch moves away with its original gate. -/
theorem paths_exist {N a : ℝ} (hN : 0<N) (ha : 0<a) (b : ℝ) :
    Nonempty (PathFamily N a b 0 0) := by
  let L := fun t => constantClock N a t/2
  let v := fun t => constantResidual N a t/2
  have zp : L 0=0 := by simp [L,constantClock]
  have vp (t : ℝ) : 0<v t := div_pos (div_pos (exp_pos _) hN) (by norm_num)
  have dL (t : ℝ) : HasDerivAt L (v t) t := (constantClock_deriv hN ha t).div_const 2
  have cL : ContDiff ℝ 1 L := by unfold L constantClock; fun_prop
  have nn {t : ℝ} (ht : 0≤t) : 0≤L t := div_nonneg (constantClock_nonneg hN ha ht) (by norm_num)
  have ml : StrictMono L := strictMono_of_deriv_pos fun t => (dL t).deriv ▸ vp t
  have avoid (z : ℝ) : ∀ᵐ t : ℝ, L t≠z := by
    exact (((Set.countable_singleton z).preimage ml.injective).ae_notMem volume)
  have ls : leftV N a b 0 0=fun t => -v t := by funext t; simp [leftV,selfVelocity,constantResidual,decay,v,neg_mul]
  have rs : rightV N a b 0 0=v := by funext t; simp [rightV,selfVelocity,constantResidual,decay,v,neg_mul]
  have repel (z t : ℝ) (ht : 0≤t) := @repelPrimitive_solves (v t) (-v t) L L z t
    (dL t) (by simpa only [neg_neg] using dL t) (nn ht) (nn ht)
  let g : ℝ → ℝ → ℝ := fun t z => contactGate (L t) (L t) (1/2) z
  have mg : Measurable (Function.uncurry g) := by
    change Measurable (fun p : ℝ×ℝ => contactGate (L p.1) (L p.1) (1/2) p.2)
    unfold contactGate
    apply Measurable.ite (measurableSet_le measurable_snd measurable_const)
    · exact Measurable.ite (measurableSet_le (cL.continuous.measurable.comp measurable_fst).neg measurable_snd)
        measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd (cL.continuous.measurable.comp measurable_fst))
        measurable_const measurable_const
  have gate (z t : ℝ) : GateAt (caught L L z t) (g t z) := by
    by_cases hz : z≤0
    · by_cases hh : -(L t)≤z
      · simpa [caught,caughtLeft,g,contactGate,hz,hh,min_eq_right (show 0≤z+L t by linarith)] using
          (gate_zero (show 1/2∈Icc (0:ℝ) 1 by norm_num))
      · have neg : z+L t<0 := by linarith
        simpa [caught,caughtLeft,g,contactGate,hz,hh,min_eq_left neg.le] using gate_neg neg
    · by_cases hh : z≤L t
      · simpa [caught,caughtRight,g,contactGate,hz,hh,max_eq_right (sub_nonpos.mpr hh)] using
          (gate_zero (show 1/2∈Icc (0:ℝ) 1 by norm_num))
      · have pos : 0<z-L t := by linarith
        simpa [caught,caughtRight,g,contactGate,hz,hh,max_eq_left pos.le] using gate_pos pos
  refine ⟨⟨repelPrimitive L L,caught L L,fun _ z => initialGate z,g,?_,?_,?_,mg,
    fun t ht z => (repel z t ht).1,fun t _ z => gate z t,?_,?_⟩⟩
  · intro z
    by_cases hz : z≤0 <;> simp [repelPrimitive,zp,hz]
  · intro z
    by_cases hz : z≤0 <;> simp [caught,caughtLeft,caughtRight,zp,hz,le_of_not_ge]
  · change Measurable (fun p : ℝ×ℝ => if 0<p.2 then (1:ℝ) else 0)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const measurable_const
  · intro z
    refine ⟨fun s t _ _ => ?_,fun s t hs _ => ?_⟩
    · change AbsolutelyContinuousOnInterval (fun t => repelPrimitive L L z t) s t
      by_cases hz : z≤0
      · simpa only [repelPrimitive,ite_eq_left hz] using
          (contDiff_const.sub cL : ContDiff ℝ 1 (fun t => z-L t)).contDiffOn.absolutelyContinuousOnInterval (a:=s) (b:=t)
      · simpa only [repelPrimitive,ite_eq_right hz] using
          (contDiff_const.add cL : ContDiff ℝ 1 (fun t => z+L t)).contDiffOn.absolutelyContinuousOnInterval (a:=s) (b:=t)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      simpa only [ls,rs,neg_neg] using repel z u (hs.trans hu.1.le)
  · intro z
    refine ⟨fun s t _ _ => ?_,fun s t _ _ => ?_⟩
    · by_cases hz : z≤0
      · simp only [caught,ite_eq_left hz]
        apply (LipschitzWith.id (α:=ℝ)).min_const (0:ℝ) |>.comp_absolutelyContinuousOnInterval
        exact (contDiff_const.add cL).contDiffOn.absolutelyContinuousOnInterval
      · simp only [caught,ite_eq_right hz]
        apply (LipschitzWith.id (α:=ℝ)).max_const (0:ℝ) |>.comp_absolutelyContinuousOnInterval
        exact (contDiff_const.sub cL).contDiffOn.absolutelyContinuousOnInterval
    · filter_upwards [ae_restrict_of_ae (μ:=volume) (avoid (-z)),ae_restrict_of_ae (μ:=volume) (avoid z)]
        with u hl hr
      by_cases hz : z≤0
      · have sol := caughtLeft_solves (R:=L) (l:=v) (r:=fun t => -v t) hz (vp u)
          (neg_neg_of_pos (vp u)) (dL u) (show z+L u≠0 by intro e; exact hl (by linarith))
        simpa only [ls,rs,neg_neg,caught,ite_eq_left hz,g,half_gate (vp _)] using sol
      · have sol := caughtRight_solves (L:=L) (l:=v) (r:=fun t => -v t) (lt_of_not_ge hz) (vp u)
          (neg_neg_of_pos (vp u)) (by simpa only [neg_neg] using dL u : HasDerivAt L (- -v u) u)
          (show z-L u≠0 by intro e; exact hr (by linarith))
        simpa only [ls,rs,neg_neg,caught,ite_eq_right hz,g,half_gate (vp _)] using sol

/-- The actual single-copy coefficient sums the time-integrated projected
moments over both oriented faces at all N nodes. -/
def physical {N : ℕ} (τ : ℝ) (f : Fin N → Bool → PathFamily N (CircleFiniteMesh.rate0 N τ) (CircleFiniteMesh.rate1 N τ) 0 0) :=
  let a := CircleFiniteMesh.rate0 N τ
  τ^2*(CircleSpectrum.k0 τ/a)*N/(2*π) * ∑ i, ∑ o,
    ∫ t in Ioi (0:ℝ), projected 0 (constantResidual N a t) ((f i o).gp t) ((f i o).gm t)

theorem physical_eq {N : ℕ} (τ : ℝ) (hn : 0<N) (ha : 0<CircleFiniteMesh.rate0 N τ)
    (f : Fin N → Bool → PathFamily N (CircleFiniteMesh.rate0 N τ) (CircleFiniteMesh.rate1 N τ) 0 0) : physical τ f=single N τ := by
  let a := CircleFiniteMesh.rate0 N τ
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have face (i : Fin N) (o : Bool) :
      (∫ t in Ioi (0:ℝ), projected 0 (constantResidual N a t) ((f i o).gp t) ((f i o).gm t)) =
        (1/((N:ℝ)*a))^2/8 := by
    rw [←constant_flux_infinite hn' ha]
    apply integral_congr_ae
    filter_upwards [path_defects hn' ha (f i o)] with t h
    rw [projected,h.1,h.2.1,constantFaceFlux]
    ring
  change τ^2*(CircleSpectrum.k0 τ/a)*N/(2*π) * (∑ i, ∑ o,
    ∫ t in Ioi (0:ℝ), projected 0 (constantResidual N a t) ((f i o).gp t) ((f i o).gm t))=_
  simp_rw [face]
  simp only [Fintype.card_bool,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ = constantCoeff τ (CircleSpectrum.k0 τ/a) a
  unfold constantCoeff
  field_simp [hn'.ne',ha.ne',pi_ne_zero]
  ring

/-- Positivity of the literal physical grid rate for both training copies. -/
theorem rate_pos {N : ℕ} (hn : 3≤N) (ho : Odd N) {τ : ℝ} (ht : 0≤τ) (hu : τ≤2) :
    0<CircleFiniteMesh.rate0 N τ := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  rw [rate_identification hn ho ht hu,gridRate,CircleSpectrum.k0,CircleFiniteCoefficient.tangent_alias_split]
  have hA := CircleFiniteCoefficient.aliasA_nonneg j
  have hB := CircleFiniteCoefficient.aliasB_pos j
  positivity

abbrev Mesh (N : ℕ) (τ : ℝ) := Fin N → Bool → PathFamily N (CircleFiniteMesh.rate0 N τ) (CircleFiniteMesh.rate1 N τ) 0 0

theorem mesh_exists {N : ℕ} (hn : 3≤N) (ho : Odd N) {τ : ℝ} (ht : 0≤τ) (hu : τ≤2) :
    Nonempty (Mesh N τ) := by
  obtain ⟨f⟩ := paths_exist (N:=(N:ℝ)) (by exact_mod_cast (show 0<N by omega)) (rate_pos hn ho ht hu) (CircleFiniteMesh.rate1 N τ)
  exact ⟨fun _ _ => f⟩

/-- Every actual oriented face family gives the same positive signed root-width
coefficient. The state and gates may be chosen independently at each orientation. -/
theorem physical_paired {N : ℕ} (hn : 3≤N) (ho : Odd N) (f : Mesh N 2) (s : Mesh N (1/2)) :
    physical 2 f - physical (1/2) s = paired N ∧ 0<paired N := by
  constructor
  · rw [physical_eq 2 (by omega) (rate_pos hn ho (by norm_num) (by norm_num)),
      physical_eq (1/2) (by omega) (rate_pos hn ho (by norm_num) (by norm_num))]
    rfl
  · exact paired_pos hn ho

private theorem rate_limit {τ : ℝ} (ht : 0≤τ) (hu : τ≤2) :
    Tendsto (fun N : ℕ => CircleFiniteMesh.rate0 N τ) atTop (𝓝 (CircleSpectrum.k0 τ)) := by
  have h := CircleKappaSpectrumLimit.zero_limit τ
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (CircleFiniteMesh.rate0_alias hn ht hu).symm

theorem single_limit {τ : ℝ} (ht : 0≤τ) (hu : τ≤2) :
    Tendsto (fun N : ℕ => single N τ) atTop (𝓝 (τ^2*π^3/(8*(2+τ)^2))) := by
  have r := rate_limit ht hu
  have k : CircleSpectrum.k0 τ ≠ 0 := by unfold CircleSpectrum.k0; positivity
  have row := (tendsto_const_nhds (x:=CircleSpectrum.k0 τ)).div r k
  have fac := ((row.const_mul (τ^2)).div ((r.pow 2).const_mul (8*π))
    (mul_ne_zero (by positivity) (pow_ne_zero _ k)))
  change Tendsto (fun N : ℕ => single N τ) atTop (𝓝 _) at fac
  have eq : τ^2*(CircleSpectrum.k0 τ / CircleSpectrum.k0 τ)/(8*π*CircleSpectrum.k0 τ^2) =
      τ^2*π^3/(8*(2+τ)^2) := by
    rw [div_self k,mul_one]
    unfold CircleSpectrum.k0
    field_simp [pi_ne_zero,show 2+τ≠0 by linarith]
  rwa [eq] at fac

/-- In the constant-target problem the non-rescaled positive coefficient has
a finite limit. Dividing it by N therefore gives zero. -/
theorem paired_limit : Tendsto paired atTop (𝓝 (21*π^3/800)) := by
  have f := single_limit (by norm_num : (0:ℝ)≤2) (by norm_num)
  have s := single_limit (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have h := f.sub s
  change Tendsto paired atTop (𝓝 _) at h
  convert h using 2
  ring

theorem normalized_limit : Tendsto (fun N : ℕ => paired N/(N:ℝ)) atTop (𝓝 0) :=
  paired_limit.div_atTop tendsto_natCast_atTop_atTop

theorem enclosure : 0.81391476285786 < 21*π^3/800 ∧ 21*π^3/800 < 0.81391476285788 := by
  have l := pow_lt_pow_left₀ pi_gt_d20 (show 0≤(3.14159265358979323846:ℝ) by norm_num) (by norm_num : (3:ℕ)≠0)
  have u := pow_lt_pow_left₀ pi_lt_d20 pi_pos.le (by norm_num : (3:ℕ)≠0)
  constructor <;> linarith only [l,u]

end CircleConstKappa
