module
public import ReLUFaceSamples
public import ReLUTypicalResidual
public import ReLUFaceTracking
import all ReLUFacePrimitive
import all ReLUFaceSamples
import all ReLUTypicalResidual
import all ReLUFacePhysical
import all ReLUUniformTracking
import Mathlib.Tactic

/-! The approximate scalar equations along conditioned sequences are obtained
from the Cartesian trajectories of the coupled network. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real CircleFlowPath CircleFiniteMesh CircleTangentDrift
open CircleKappaLargeGrid CircleStrataDynamics CircleReLUFaceStability
open scoped Topology
namespace CircleFiniteWidth.ReLUFaceSampleWindows
open ReLUExperiment ReLUFaceSamples ReLUFaceOrientation ReLUTargetModes ReLUTypicalResidual
open ReLUUniformTracking ReLUMirroredLocalization ReLUTubeMeasure

abbrev side (N : ℕ) (β : ℝ) (q : Bool) (i : Fin N) (d : Bool) (right : Bool) :=
  (if right then rightV else leftV) N (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q))
    (β*cos (angle N i)) (β*CircleFiniteMesh.speed N i d)

def orbit {N L : ℕ} (i : Fin N) (q : Bool) (Z : Trajectories L) (z : Sample L) (j : Fin L)
    (a : ℝ) (b : Bool) :=
  normalCoord (widthScale (L+L)) (SmoothBias.rate q) (Z q z) (particleBySign j a b) (circleInput N i)

theorem orbit_zero {N L : ℕ} (i : Fin N) {y : Fin N→ℝ} (q : Bool) {Z : Trajectories L}
    (P : Physical y Z) (z : Sample L) (j : Fin L) {p : Marks} (h : mark (angle N i) z j=p)
    (b : Bool) : orbit i q Z z j p.1.1 b 0=p.2/(SmoothBias.rate q*|p.1.1|) :=
  initial_normal i P q (mirrorBySign p.1.1 b) z j h

theorem budget_nn {N L : ℕ} (hN : 0<N) (β : ℝ) (z₀ : State (L+L)) (j : Fin (L+L)) :
    0 ≤ windowBudget (N:=N) β z₀ j := by
  have hc := contraction_pos hN
  have hR : 0≤ initialSize (target N β) := norm_nonneg _
  unfold windowBudget gamma radius radiusFactor widthRoot length
  positivity

/-- Both physical sign branches see the same vanishing error and initial
label, uniformly across all other neurons on the common localization event. -/
theorem windows {N : ℕ} [NeZero N] (hn : 3≤N) (odd : Odd N) (i : Fin N) (β : ℝ) (q : Bool)
    (T : ℝ) (ht : 0≤T) (w : ℕ→ℕ) (hw : Tendsto w atTop atTop)
    (Z : (k : ℕ) → Trajectories (w k)) (P : ∀ k, Physical (target N β) (Z k))
    (z : (k : ℕ) → Sample (w k)) (good : ∀ k, z k ∈ typicalSet (target N β) (w k))
    (j : (k : ℕ) → Fin (w k)) {p : Marks} (marked : ∀ k, mark (angle N i) (z k) (j k)=p)
    (ha : p.1.1≠0) (hb : p.1.2≠0) :
    ∃ E : ℕ→ℝ, Tendsto E atTop (𝓝 0) ∧ (∀ k, 0≤E k) ∧ ∀ᶠ k : ℕ in atTop, ∀ b : Bool,
      Window (fun t => (if b then -1 else 1)*side N β q i (decide (0<p.1.2)) false t)
        (fun t => (if b then -1 else 1)*side N β q i (decide (0<p.1.2)) true t)
        (orbit i q (Z k) (z k) (j k) p.1.1 b) 0 T (E k) := by
  let y := target N β
  let τ := SmoothBias.rate q
  let d := decide (0<p.1.2)
  let E := fun k => radius y (w k)*√(p.1.1^2+p.1.2^2+(physicalScale (w k)*p.2)^2)/|p.1.1| *
    (√N*initialSize y)+gamma N β (w k)
  have hc := contraction_pos (NeZero.pos N)
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have rho : Tendsto (fun k => radius y (w k)) atTop (𝓝 0) :=
    (show Tendsto (radius y) atTop (𝓝 0) from tendsto_const_nhds.div_atTop widthRoot_infty).comp hw
  have e0 : Tendsto E atTop (𝓝 0) := by
    simpa only [E,Function.comp_apply,zero_mul,zero_div,zero_add] using
      ((((rho.mul (marked_length_limit w hw p)).div_const |p.1.1|).mul_const (√N*initialSize y)).add ((gamma_zero N β).comp hw))
  have budget (k) (b : Bool) : windowBudget (N:=N) β (Z k q (z k) 0) (particleBySign (j k) p.1.1 b)=E k := by
    rw [windowBudget,(P k).initial,signed_abs i _ _ _ (marked k),particleBySign,marked_length i _ _ (mirrorBySign p.1.1 b) (marked k)]
  refine ⟨E,e0,(fun k => (budget k false) ▸ budget_nn (NeZero.pos N) β _ _),?_⟩
  have ox := fun b => other_nodes odd i w hw z j marked hb _ rho (mirrorBySign p.1.1 b)
  filter_upwards [hw.eventually (typical_localization hn odd y),hw.eventually (window_error hn odd β),
    eventually_all.mpr ox] with k loc err outside
  intro b
  let s := Z k q (z k)
  let J := particleBySign (j k) p.1.1 b
  let g₀ := fun l : Fin N => actualGate (pre (s 0) J (circleInput N l))
  have init : s 0=initial (z k) := (P k).initial q (z k)
  have a : s 0 (J,0)=(if b then -1 else 1)*|p.1.1| := init ▸ signed_readout i _ _ b (marked k)
  have nz : s 0 (J,0)≠0 := by rw [a]; cases b <;> simp [ha]
  have signA : s 0 (J,0)/|s 0 (J,0)|=(if b then -1 else 1) := by
    rw [a]; cases b <;> simp [ha]
  have orien : ∀ l : Fin N, l≠i → g₀ l=tangentGate i d l := by
    simpa only [g₀,init,J,particleBySign,d] using off_orientation i _ _ _ (marked k) (outside b)
  have orient (R : Fin N→ℝ) : ReLUFacePrimitive.ambient (circleInput N) i g₀ R =
      ReLUFacePrimitive.ambient (circleInput N) i (tangentGate i d) R := by
    unfold ReLUFacePrimitive.ambient
    congr 2
    exact Finset.sum_congr rfl fun l hl => by rw [orien l (Finset.ne_of_mem_erase hl)]
  have left (t) : ReLUFacePrimitive.ambient (circleInput N) i g₀ (raw N τ β t)=side N β q i d false t :=
    (orient _).trans (physical_sides hn odd τ β t i d).1
  have right (t) : ReLUFacePrimitive.ambient (circleInput N) i g₀ (raw N τ β t)+(-(raw N τ β t i)/N)=side N β q i d true t := by
    rw [orient]; exact (physical_sides hn odd τ β t i d).2
  have op : 0<widthScale (w k+w k) := by
    have h := (Nat.zero_le (j k).val).trans_lt (j k).isLt
    unfold widthScale; positivity
  have win := approximate_physical_window op (SmoothBias.rate_pos q) ht i J ((P k).flow q (z k) T ht) nz
    (by rw [node_dot,sub_self,cos_zero]) grid_unit (fun l => by rw [node_dot]; exact abs_cos_le_one _)
    (fun t ht' => (loc (Z k) (P k) (z k) (good k) q T ht).tube t (by simpa only [uIcc_of_le ht] using ht'))
    (fun l hl => by rw [(P k).initial]; exact (le_max_left _ _).trans_lt (outside b l hl)) (raw N τ β)
    (err (Z k) (P k) (z k) (good k) q T J)
  change Window (fun t => (s 0 (J,0)/|s 0 (J,0)|)*ReLUFacePrimitive.ambient _ i g₀ (raw N τ β t))
    (fun t => (s 0 (J,0)/|s 0 (J,0)|)*(ReLUFacePrimitive.ambient _ i g₀ (raw N τ β t)+(-raw N τ β t i/N)))
    _ 0 T _ at win
  simp_rw [right] at win
  simp only [signA,left] at win
  rw [←budget k b]
  exact win

end CircleFiniteWidth.ReLUFaceSampleWindows
