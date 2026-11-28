module
public import ReLUResonantFixedMark
import all ReLUMarkedSplit
import all ReLUResonantFixedMark
import all ReLUFaceSampleWindows
import all ReLUSymmetricRelease
import all ReLUImmediate
import all SmoothBias
import all ReLUPhysicalRoots
import all ReLUFixedMark
import all NGridIdentification
import Mathlib.Tactic

/-! The outgoing modulus of an actual trapped three-node particle. The
formula includes the Cartesian factor 1/6 and either order of the two roots. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory CircleFiniteMesh CircleKappaLargeGrid CircleReLUFaceStability
open scoped Topology
namespace CircleFiniteWidth.ReLUTrappedModulus
open ReLUExperiment ReLUPhysicalRoots ReLUUniformTracking ReLUTubeMeasure
open ReLUImmediate ReLUSymmetricRelease ReLUFaceSampleWindows ReLUFixedMark

/-- A trapped particle leaves with the integral of the magnitudes of the
outgoing fields. The assertion includes every strict interior initial label. -/
private theorem trapped {ζ H : ℝ} (hH : T<H) (inside : |ζ| < slabWidth a b)
    {l r X : ℕ → ℝ → ℝ} {p q D E : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 T)) (hq : Tendsto q atTop (𝓝 T))
    (he : Tendsto E atTop (𝓝 0)) (hd : Tendsto D atTop (𝓝 0))
    (hi : ∀ n,X n 0=ζ)
    (population : ∀ n,Window (fun t => -w a b t) (w a b) (X n) 0 H (E n))
    (exactW : ∀ n,Window (l n) (r n) (X n) 0 H 0)
    (field : ∀ n,SplitFields (w a b) (l n) (r n) (p n) (q n) H 3 (D n)) :
    Tendsto (fun n => |X n H|) atTop (𝓝 (∫ t in T..H,w a b t)) := by
  have ord := ReLUResonance.rate_orders.1
  have cap := capture_at_split ord inside hp he (by simp [hi])
    (fun n => (field n).separated.le.trans (field n).stop)
    (fun n => (population n).restrict le_rfl (ReLUResonance.time_pos ord).le hH.le)
    exactW (fun n => (field n).inward)
  obtain ⟨k,hk⟩ := eventually_atTop.mp cap
  apply (tendsto_add_atTop_iff_nat k).mp
  let j := fun n : ℕ => n+k
  exact resonant_release_convergence (p:=p ∘ j) (q:=q ∘ j) (D:=D ∘ j)
    (l:=fun n => l (j n)) (r:=fun n => r (j n)) (X:=fun n => X (j n))
    (hp.comp (tendsto_add_atTop_nat k)) (hq.comp (tendsto_add_atTop_nat k))
    (hd.comp (tendsto_add_atTop_nat k)) (w_cont a b)
    (fun n => ⟨(field (j n)).separated,(field (j n)).stop⟩)
    (fun n => (exactW (j n)).restrict (field (j n)).start ((field (j n)).separated.le.trans (field (j n)).stop) le_rfl)
    (fun n => hk (j n) (by dsimp [j];omega)) (fun n => (field (j n)).left)
    (fun n => (field (j n)).right) (fun n => (field (j n)).transit)
    (fun n => (field (j n)).bounded) (fun n => (field (j n)).outward) (fun n => (field (j n)).error)

/-- Every strictly interior fixed mark has this positive outgoing displacement
along every retained physical sequence. There is no sign choice in its limit. -/
theorem physical {i : Fin 3} {H δ : ℝ} (late : T<H) (hδ : 0<δ)
    (width : ℕ → ℕ) (hw : Tendsto width atTop atTop) (Z : (k : ℕ) → Trajectories (width k))
    (P : ∀ k,Physical (ReLUTargetModes.target 3 1) (Z k)) (z : (k : ℕ) → Sample (width k))
    (good : ∀ k,z k∈typicalSet (ReLUTargetModes.target 3 1) (width k)) (j : (k : ℕ) → Fin (width k))
    {m : Marks} (marked : ∀ k,mark (angle 3 i) (z k) (j k)=m) (ha : m.1.1≠0) (hb : m.1.2≠0)
    (zero : speed 3 i (direction m)=0)
    (split : ∀ k,z k∉rootEvent δ i (threeNeighbor i (direction m)) (Z k))
    (inside : |label false m| < slabWidth a b) :
    let d := ∫ t in T..H,ReLUResonance.R a b t/6
    0<d ∧ Tendsto (fun k => |orbit i false (Z k) (z k) (j k) m.1.1 true H|) atTop (𝓝 d) := by
  dsimp only
  simp_rw [←w_eq]
  have ord := ReLUResonance.rate_orders.1
  constructor
  · exact intervalIntegral.integral_pos late (w_cont a b).continuousOn (fun t h => (sign_after ord h.1).le)
      ⟨H,⟨late.le,le_rfl⟩,sign_after ord late⟩
  let X := fun k => orbit i false (Z k) (z k) (j k) m.1.1 true
  obtain ⟨E,he,_,win⟩ := windows (by decide : 3 ≤ 3) (by decide) i 1 false H
    ((ReLUResonance.time_pos ord).le.trans late.le) width hw Z P z good j marked ha hb
  obtain ⟨u,D,hu,hd,exactFields⟩ := ReLUSplitEvent.marked_split late hδ width hw Z P z good j marked ha hb zero split
  obtain ⟨p,q,hp,hq,fields⟩ := ReLUFixedMark.select_roots hu exactFields
  have wr : ∀ᶠ n in atTop, Window (fun t => -w a b t) (w a b) (X n) 0 H (E n) := by
    filter_upwards [win] with n h
    have hc := ReLUMixedCanonical.center zero
    have hτ : SmoothBias.rate false=1/2 := rfl
    have hx : Window (fun t => -leftV 3 a b (-1/2) 0 t) (fun t => -rightV 3 a b (-1/2) 0 t) (X n) 0 H (E n) := by
      simpa only [X,side,Nat.cast_ofNat,Bool.false_eq_true,ite_true,ite_false,neg_one_mul,one_mul,
        (n3_rates _).1,(n3_rates _).2,hτ,zero,hc,direction] using h true
    simpa only [(sides a b).1,(sides a b).2,neg_neg] using hx
  obtain ⟨k,hk⟩ := eventually_atTop.mp (wr.and fields)
  apply (tendsto_add_atTop_iff_nat k).mp
  exact trapped late inside (hp.comp (tendsto_add_atTop_nat k)) (hq.comp (tendsto_add_atTop_nat k))
    (he.comp (tendsto_add_atTop_nat k)) (hd.comp (tendsto_add_atTop_nat k))
    (fun n => orbit_zero i false (P (n+k)) _ _ (marked (n+k)) true)
    (fun n => (hk (n+k) (by omega)).1) (fun n => (hk (n+k) (by omega)).2.1)
    (fun n => (hk (n+k) (by omega)).2.2)

end CircleFiniteWidth.ReLUTrappedModulus
