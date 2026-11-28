module
public import ReLUSymmetricRelease
public import ReLUCanonicalPrimitive
public import ReLUAdaptiveMarks
import all ReLUFaceStability
import all ReLUImmediate
import all ReLUFaceTracking
import all ReLUCanonicalPrimitive
import all KappaPositive
import all KappaLargeGrid
import all KappaPathTrace
import all KappaGateEnvelope
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! From an arbitrary sequence of physical measured face histories to the
canonical finite-horizon Gaussian mark. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory CircleKink CircleKappa CircleKappaLargeGrid CircleKappaGate
open CircleReLUFaceStability CircleFiniteWidth.ReLUFaceTracking CircleFiniteWidth.ReLUSymmetricRelease
open CircleFiniteWidth.ReLUGaussianFlux CircleFiniteWidth.ReLUTubeMeasure
open scoped Topology
namespace CircleFiniteWidth.ReLUFaceLabelLimit

/-- The same endpoint expression applies to the actual and reference signed branches. -/
def orbit (N a b c C T z xp xm : ℝ) :=
  (2*initGate z-1)*(∫ t in (0:ℝ)..T,leftV N a b c C t+selfVelocity N a b c t*initGate z)-(xp-xm)/2

theorem tracks_eventually {l r Y : ℝ → ℝ} {T : ℝ} (h : Tracks l r Y T)
    {X : ℕ → ℝ → ℝ} {E : ℕ → ℝ} (x : ∀ᶠ n in atTop,Window l r (X n) 0 T (E n))
    (nn : ∀ n,0 ≤ E n) (e : Tendsto E atTop (𝓝 0)) (init : Tendsto (fun n => X n 0) atTop (𝓝 (Y 0))) :
    ∀ t∈Icc 0 T,Tendsto (fun n => X n t) atTop (𝓝 (Y t)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp x
  intro t ht
  apply (tendsto_add_atTop_iff_nat k).mp
  exact h (fun n => X (n+k)) (fun n => E (n+k)) (fun n => hk _ (by omega))
    (fun n => nn _) (e.comp (tendsto_add_atTop_nat k)) (init.comp (tendsto_add_atTop_nat k)) t ht

theorem prefix_of_moduli {N a b c C T z : ℝ} {f : PathFamily N a b c C} (ht : 0 ≤ T)
    {Xp Xm : ℕ → ℝ → ℝ} {F E : ℕ → ℝ}
    (p : Tendsto (fun n => |Xp n T|) atTop (𝓝 |f.xp z T|))
    (m : Tendsto (fun n => |Xm n T|) atTop (𝓝 |f.xm z T|))
    (he : Tendsto E atTop (𝓝 0))
    (primitive : ∀ᶠ n in atTop, |F n-orbit N a b c C T z (|Xp n T|) (|Xm n T|)| ≤ E n*T) :
    Tendsto F atTop (𝓝 (prefixLabel f T z)) := by
  let O := fun n => orbit N a b c C T z (|Xp n T|) (|Xm n T|)
  let O₀ := orbit N a b c C T z (|f.xp z T|) (|f.xm z T|)
  have ho : Tendsto O atTop (𝓝 O₀) := ((p.sub m).div_const 2).const_sub _
  have diff : Tendsto (fun n => F n-O n) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq,sub_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) primitive
    simpa only [zero_mul] using he.mul_const T
  have ref : prefixLabel f T z=O₀ := prefix_primitive f ht z
  rw [ref]
  simpa only [zero_add,sub_add_cancel] using diff.add ho

theorem regular_prefix {N a b c C T z : ℝ} {f : PathFamily N a b c C} (ht : 0 ≤ T)
    (tracks : PairTracks f T z) {Xp Xm : ℕ → ℝ → ℝ} {F E : ℕ → ℝ}
    (xp : ∀ᶠ n in atTop,Window (leftV N a b c C) (rightV N a b c C) (Xp n) 0 T (E n))
    (xm : ∀ᶠ n in atTop,Window (fun t => -leftV N a b c C t) (fun t => -rightV N a b c C t) (Xm n) 0 T (E n))
    (inp : ∀ n,Xp n 0=z) (inm : ∀ n,Xm n 0=z) (nn : ∀ n,0 ≤ E n) (he : Tendsto E atTop (𝓝 0))
    (primitive : ∀ᶠ n in atTop, |F n-orbit N a b c C T z (|Xp n T|) (|Xm n T|)| ≤ E n*T) :
    Tendsto F atTop (𝓝 (prefixLabel f T z)) := by
  apply prefix_of_moduli ht _ _ he primitive
  · exact (tracks_eventually tracks.1 xp nn he (by simp [inp,f.xp0]) T ⟨ht,le_rfl⟩).abs
  · exact (tracks_eventually tracks.2 xm nn he (by simp [inm,f.xm0]) T ⟨ht,le_rfl⟩).abs

/-- The epsilon-thick region at a common zero uses the exact physical split only on
the minus branch. The observed signed score converges to the same canonical mark
regardless of the side to which the captured mass exits. -/
theorem resonant_prefix {a b T : ℝ} (h : b<a) (late : ReLUResonance.zeroTime a b ≤ T)
    (f : PathFamily 3 a b (-1/2) 0) (im : ReLUImmediate.Immediate f) :
    ∀ᵐ z : ℝ,∀ {Xp Xm l r : ℕ → ℝ → ℝ} {p q E D F : ℕ → ℝ} {V : ℝ},
      (∀ᶠ n in atTop,Window (leftV 3 a b (-1/2) 0) (rightV 3 a b (-1/2) 0) (Xp n) 0 T (E n)) →
      (∀ᶠ n in atTop,Window (fun t => -leftV 3 a b (-1/2) 0 t) (fun t => -rightV 3 a b (-1/2) 0 t) (Xm n) 0 T (E n)) →
      (∀ᶠ n in atTop,Window (l n) (r n) (Xm n) 0 T 0 ∧ SplitFields (ReLUImmediate.w a b) (l n) (r n) (p n) (q n) T V (D n)) →
      Tendsto p atTop (𝓝 (ReLUResonance.zeroTime a b)) → Tendsto q atTop (𝓝 (ReLUResonance.zeroTime a b)) →
      (∀ n,Xp n 0=z) → (∀ n,Xm n 0=z) → (∀ n,0 ≤ E n) → Tendsto E atTop (𝓝 0) → Tendsto D atTop (𝓝 0) →
      (∀ᶠ n in atTop, |F n-orbit 3 a b (-1/2) 0 T z (|Xp n T|) (|Xm n T|)| ≤ E n*T) →
      Tendsto F atTop (𝓝 (prefixLabel f T z)) := by
  filter_upwards [slow_center_release_tracking h late f im,volume.ae_ne (0:ℝ)] with z hz nz
  intro Xp Xm l r p q E D F V xp xm actual hp hq inp inm nn he hd prim
  have hT := (ReLUResonance.time_pos h).le.trans late
  apply prefix_of_moduli hT _ _ he prim
  · exact (tracks_eventually (slow_center_plus h late f nz) xp nn he (by simp [inp,f.xp0]) T ⟨hT,le_rfl⟩).abs
  · obtain ⟨k,hk⟩ := eventually_atTop.mp (actual.and xm)
    apply (tendsto_add_atTop_iff_nat k).mp
    have xx (n : ℕ) : Window (fun t => -ReLUImmediate.w a b t) (ReLUImmediate.w a b) (Xm (n+k)) 0 T (E (n+k)) := by
      simpa only [(ReLUImmediate.sides a b).1,(ReLUImmediate.sides a b).2,neg_neg] using (hk (n+k) (by omega)).2
    exact hz (p:=fun n => p (n+k)) (q:=fun n => q (n+k)) (D:=fun n => D (n+k)) (E:=fun n => E (n+k))
      (X:=fun n => Xm (n+k)) (V:=V) (l:=fun n => l (n+k)) (r:=fun n => r (n+k))
      (fun n => (hk _ (by omega)).1.1) xx (fun n => (hk _ (by omega)).1.2)
      (hp.comp (tendsto_add_atTop_nat k)) (hq.comp (tendsto_add_atTop_nat k)) (fun n => nn _)
      (he.comp (tendsto_add_atTop_nat k)) (hd.comp (tendsto_add_atTop_nat k)) (by simp [inm])

end CircleFiniteWidth.ReLUFaceLabelLimit
