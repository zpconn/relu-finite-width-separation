module
public import ReLUFaceSampleWindows
public import ReLUPreReleaseSymmetry
public import ReLUAdaptiveMarks
public import ReLUResonanceRoots
import all ReLUPreReleaseSymmetry
import all ReLUPreReleaseFaces
import all ReLUFaceSampleWindows
import all NGridIdentification
import all KappaLargeGrid
import all KappaPathTrace
import all KappaPositive
import all CircleEscape
import all MirrorParity
import all ReLUResonance
import Mathlib.Tactic

/-! The microscopic pre-release row primitive evaluated on the two actual
particles of a conditioned Gaussian pair. -/
@[expose] public section
noncomputable section
open Filter Set Real MeasureTheory CircleReLUFaceStability CircleFiniteMesh CircleFlowPath CircleKink
open CircleKappa CircleKappaLargeGrid
open scoped Topology
namespace CircleFiniteWidth.ReLUPreReleaseSample
open ReLUExperiment ReLUPreReleaseFaces ReLUTubeMeasure ReLUFaceSampleWindows ReLUUniformTracking

abbrev y := ReLUTargetModes.target 3 1

theorem side_forms (i : Fin 3) (o d : Bool) (t : ℝ) :
    (if !d then -1 else 1)*side 3 1 false i o false t=left (neighbor i o) d t ∧
    (if !d then -1 else 1)*side 3 1 false i o true t=right i (neighbor i o) d t := by
  have eqn : threeNeighbor i o=neighbor i o := by fin_cases i <;> cases o <;> decide
  have id := three_centered_velocity (exp (-a*t)) (exp (-b*t)) i o
  rw [eqn] at id
  have md (j : Fin 3) : r j t= -exp (-a*t)-exp (-b*t)*cos (angle 3 j) := rfl
  simp only [side,SmoothBias.rate,Bool.false_eq_true,↓reduceIte,one_mul,
    (n3_rates (1/2)).1,(n3_rates (1/2)).2,leftV,rightV,selfVelocity,decay,left,right,md]
  change ((if !d then (-1:ℝ) else 1)*(_*exp (-b*t)-(_+_*exp (-b*t))/3/2)=_) ∧
    ((if !d then (-1:ℝ) else 1)*(_*exp (-b*t)+(_+_*exp (-b*t))/3/2)=_)
  rw [show N3RateData.rate0 (1/2)=a from rfl]
  cases d <;> simp only [sg,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    one_mul,neg_one_mul] <;> constructor <;> linarith only [id]

private theorem hT : 0≤T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le

/-- An approximate orbit cannot escape to infinity on the fixed observation
interval as long as the uniform error in the two velocities is at most one. -/
theorem orbit_bound (i k : Fin 3) (d : Bool) {E : ℝ} {x : ℝ→ℝ}
    (h : Window (left k d) (right i k d) x 0 T E) (he : E≤1)
    {t : ℝ} (ht : t∈Icc 0 T) : |x t|≤|x 0|+2*T := by
  have vel : ∀ᵐ s ∂volume.restrict (Ioc 0 T), |deriv x s|≤2 := by
    filter_upwards [h.ode,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s w hs
    obtain ⟨g,v,hg,hv,err⟩ := w
    rw [hv.deriv]
    have rl := r_bound k hs.1.le
    have ri := r_bound i hs.1.le
    have l : |left k d s|≤1 := by rw [left,abs_mul,signs,one_mul,abs_div];norm_num;linarith
    have r' : |right i k d s|≤1 := by
      rw [right,abs_mul,signs,one_mul]
      have b := abs_sub_le (r k s/6) 0 (r i s/3)
      norm_num [abs_div] at b
      linarith
    have bd : |normalVelocity (left k d s) (right i k d s) g|≤1 := by
      unfold normalVelocity
      apply (abs_add_le ..).trans
      simp only [abs_mul,abs_of_nonneg (sub_nonneg.mpr hg.2.1),abs_of_nonneg hg.1]
      nlinarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hg.2.1),
        mul_le_mul_of_nonneg_left r' hg.1]
    have tri := abs_sub_le v (normalVelocity (left k d s) (right i k d s) g) 0
    simp only [sub_zero] at tri
    linarith only [he,err,bd,tri]
  have b := ReLUResonanceRoots.increment_abs hT h.ac vel (left_mem_Icc.mpr hT) ht
  rw [sub_zero,abs_of_nonneg ht.1] at b
  have c := abs_sub_le (x t) (x 0) 0
  simp only [sub_zero] at c
  linarith [ht.2]

/-- For arbitrary other neurons and arbitrary physical Clarke trajectories,
the weighted row response of the marked particle converges to its selected
hard-face response. Both the initial coordinate and its velocities are read
from the Cartesian training network. -/
theorem orbit_branch_convergence (X : Family) (H : Solves X) (i : Fin 3) (d : Bool)
    (w : ℕ→ℕ) (hw : Tendsto w atTop atTop) (Z : (n : ℕ) → Trajectories (w n))
    (P : ∀ n, Physical y (Z n)) (z : (n : ℕ) → Sample (w n))
    (good : ∀ n,z n∈typicalSet y (w n)) (j : (n : ℕ)→Fin (w n)) {p : Marks}
    (marked : ∀ n,mark (angle 3 i) (z n) (j n)=p)
    (ha : p.1.1≠0) (hb : p.1.2≠0) (hn : p.2≠0) :
    Tendsto (fun n => branch i (offNode i p) d (initGate p)
      (orbit i false (Z n) (z n) (j n) p.1.1 (!d))) atTop (𝓝 (response X i d p)) := by
  obtain ⟨E,he,e,wins⟩ := windows (by decide : 3≤3) (by decide) i 1 false T hT w hw Z P z good j marked ha hb
  have a0 (n) : orbit i false (Z n) (z n) (j n) p.1.1 (!d) 0=label p :=
    orbit_zero i false (P n) (z n) (j n) (marked n) (!d)
  have win := wins.mono fun n h => h (!d)
  simp_rw [(side_forms i (decide (0<p.1.2)) d _).1,(side_forms i (decide (0<p.1.2)) d _).2] at win
  obtain ⟨K,hK⟩ := eventually_atTop.mp (win.and (he.eventually_le_const (by norm_num : (0:ℝ)<1)))
  apply (tendsto_add_atTop_iff_nat K).mp
  apply branch_convergence i _ (neighbor_other i _) d _ (M:=|label p|+2*T)
    (div_ne_zero hn (mul_ne_zero (by norm_num) (abs_ne_zero.mpr ha))) (H.starts i d p)
    (by simp only [a0];exact tendsto_const_nhds)
    (fun n => (hK (n+K) (by omega)).1) (H.equation i d p T ⟨hT,le_rfl⟩)
    (fun n => e (n+K)) (he.comp (tendsto_add_atTop_nat K))
  intro n t ht
  simpa only [a0] using orbit_bound i _ d (hK (n+K) (by omega)).1 (hK (n+K) (by omega)).2 ht

end CircleFiniteWidth.ReLUPreReleaseSample
