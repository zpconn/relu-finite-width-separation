module
public import ReLUFaceLabelLimit
public import ReLUFaceSampleWindows
public import ReLUProjectedDrift
import all ReLUFaceSamples
import all ReLUFaceSampleWindows
import all ReLUTypicalResidual
import all ReLUFacePrimitive
import all ReLUFaceOrientation
import all ReLUExperiment
import all ReLUGaussianFlux
import all KappaPathTrace
import all KappaLargeGrid
import all KappaPositive
import all KappaGateEnvelope
import all CircleFlowPath
import all CircleTangentDrift
import Mathlib.Tactic

/-! The unsorted paired gate score observed at a physical node, on every seed and
without masking the marked node itself. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleFlowPath CircleTangentDrift CircleFiniteMesh
open CircleKink CircleKappa CircleKappaLargeGrid CircleKappaGate CircleStrataDynamics CircleReLUFaceStability
open CircleFiniteWidth.ReLUFaceSamples CircleFiniteWidth.ReLUTargetModes CircleFiniteWidth.ReLUExperiment
open CircleFiniteWidth.ReLUTubeMeasure CircleFiniteWidth.ReLUFaceOrientation
open scoped Topology
namespace CircleFiniteWidth.ReLUFaceObserved

abbrev shape (N : ℕ) (β : ℝ) (i : Fin N) := β*cos (angle N i)
abbrev center (N : ℕ) (β : ℝ) (i : Fin N) (d : Bool) := β*CircleFiniteMesh.speed N i d
abbrev left (N : ℕ) (β : ℝ) (q : Bool) (i : Fin N) (d : Bool) :=
  leftV N (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q)) (shape N β i) (center N β i d)
abbrev self (N : ℕ) (β : ℝ) (q : Bool) (i : Fin N) :=
  selfVelocity N (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q)) (shape N β i)

def integrand {N L : ℕ} (i : Fin N) (β : ℝ) (q : Bool) (g : ℝ → Fin N → Fin (L+L) → ℝ)
    (z : Sample L) (j : Fin L) (t : ℝ) :=
  let p := mark (angle N i) z j
  let h := initGate p.2
  let gp := g t i (particle j false)
  let gm := g t i (particle j true)
  projectedFace (left N β q i (decide (0<p.1.2)) t) (self N β q i t)
    (gp+gm-2*h) (gp^2+gm^2-2*h^2)

def score {N L : ℕ} (i : Fin N) (β : ℝ) (q : Bool) (T : ℝ) (g : ℝ → Fin N → Fin (L+L) → ℝ)
    (z : Sample L) (j : Fin L) := ∫ t in (0:ℝ)..T,integrand i β q g z j t

def weightedScore {N L : ℕ} (i : Fin N) (β : ℝ) (q : Bool) (T : ℝ) (g : ℝ → Fin N → Fin (L+L) → ℝ)
    (z : Sample L) (j : Fin L) := (SmoothBias.rate q*(z j).1^2/2)*score i β q T g z j

theorem initial_gate {N L : ℕ} (i : Fin N) (z : Sample L) (j : Fin L) (b : Bool) :
    actualGate (pre (initial z) (particle j b) (circleInput N i))=initGate (mark (angle N i) z j).2 := by
  have pos : 0<physicalScale L := by
    have hL := (Nat.zero_le j.val).trans_lt j.isLt
    unfold physicalScale;positivity
  rw [(mark_geometry i z j b rfl).2.2.1]
  unfold actualGate initGate
  simp only [mul_pos_iff_of_pos_left pos]

theorem init_normal_gate {τ : ℝ} (ht : 0<τ) (p : Marks) (hn : p.1.1≠0) :
    initGate p.2=initGate (p.2/(τ*|p.1.1|)) := by
  unfold initGate
  simp only [div_pos_iff_of_pos_right (mul_pos ht (abs_pos.mpr hn))]

theorem integrand_sorted {N L : ℕ} (i : Fin N) (β : ℝ) (q : Bool) (g : ℝ → Fin N → Fin (L+L) → ℝ)
    (z : Sample L) (j : Fin L) {p : Marks} (hm : mark (angle N i) z j=p) (t : ℝ) :
    integrand i β q g z j t =
      let h := initGate p.2
      let gp := g t i (particleBySign j p.1.1 false)
      let gm := g t i (particleBySign j p.1.1 true)
      projectedFace (left N β q i (decide (0<p.1.2)) t) (self N β q i t)
        (gp+gm-2*h) (gp^2+gm^2-2*h^2) := by
  unfold integrand particleBySign mirrorBySign
  rw [hm]
  split_ifs <;> simp only [Bool.not_false,Bool.not_true]; ring_nf

private theorem flux_bound {u s g k h : ℝ} (hg : g∈Icc (0:ℝ) 1) (hk : k∈Icc (0:ℝ) 1) (hh : h∈Icc (0:ℝ) 1) :
    |projectedFace u s (g+k-2*h) (g^2+k^2-2*h^2)| ≤ 2*(|s|/2+|u|)+2*|s| := by
  have bound (x y z : ℝ) (bx : x∈Icc (0:ℝ) 1) (by' : y∈Icc (0:ℝ) 1) (bz : z∈Icc (0:ℝ) 1) :
      |x+y-2*z| ≤ 2 := abs_le.mpr ⟨by linarith [bx.1,by'.1,bz.2],by linarith [bx.2,by'.2,bz.1]⟩
  have sq' (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : x^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ hx.1 hx.2⟩
  have su := abs_sub (s/2) u
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at su
  have a := mul_le_mul su (bound _ _ _ hg hk hh) (abs_nonneg _) (add_nonneg (by positivity) (abs_nonneg _))
  have b := mul_le_mul_of_nonneg_left (bound _ _ _ (sq' _ hg) (sq' _ hk) (sq' _ hh)) (abs_nonneg s)
  have sum := abs_sub ((s/2-u)*(g+k-2*h)) (s*(g^2+k^2-2*h^2))
  simp only [abs_mul] at sum
  unfold projectedFace
  linarith

theorem integrand_integrable {N L : ℕ} (i : Fin N) (β : ℝ) (q : Bool)
    (g : ℝ → Fin N → Fin (L+L) → ℝ) (z : Sample L) (j : Fin L) {T : ℝ} (ht : 0 ≤ T)
    (mg : Measurable g) (range : ∀ᵐ t ∂volume.restrict (Ioc 0 T),∀ i j,g t i j∈Icc (0:ℝ) 1) :
    IntervalIntegrable (integrand i β q g z j) volume 0 T := by
  let p := mark (angle N i) z j
  let U := left N β q i (decide (0<p.1.2))
  let S := self N β q i
  have cu := cont_left N (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q)) (shape N β i) (center N β i (decide (0<p.1.2)))
  have cs : Continuous S := by unfold S self selfVelocity decay;fun_prop
  have cap : Continuous (fun t => 2*(|S t|/2+|U t|)+2*|S t|) := by fun_prop (disch := exact cu)
  have me (k : Fin (L+L)) : Measurable (fun t => g t i k) := (measurable_pi_apply k).comp ((measurable_pi_apply i).comp mg)
  have mg' : Measurable (integrand i β q g z j) := by
    unfold integrand projectedFace
    change Measurable (fun t => (S t/2-U t)*(_+_-_)-S t*(_+_-_))
    fun_prop (disch := first | exact cu.measurable | exact cs.measurable | exact me _)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  apply (cap.intervalIntegrable 0 T).1.mono' mg'.aestronglyMeasurable
  filter_upwards [range] with t hg
  rw [Real.norm_eq_abs]
  apply flux_bound (hg i _) (hg i _)
  unfold initGate;split <;> norm_num

end CircleFiniteWidth.ReLUFaceObserved
