module
public import ReLUFaceObserved
import all ReLUFaceObserved
import all ReLUFaceSamples
import all ReLUFaceSampleWindows
import all ReLUFacePrimitive
import all ReLUTypicalResidual
import all ReLUExperiment
import all ReLUBulk
import all CircleFlowPath
import all CircleTangentDrift
import all CircleEscape
import all KappaPathTrace
import all KappaLargeGrid
import all KappaPositive
import Mathlib.Tactic

/-! Bound the measured, unsorted per-node score on the full finite networks
using the *same* gate representative as the coupled matrix drift. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleFlowPath CircleTangentDrift CircleFiniteMesh
open CircleKink CircleKappa CircleKappaLargeGrid CircleKappaGate CircleStrataDynamics CircleReLUFaceStability
open CircleFiniteWidth.ReLUFaceSamples CircleFiniteWidth.ReLUTargetModes CircleFiniteWidth.ReLUExperiment
open CircleFiniteWidth.ReLUTubeMeasure CircleFiniteWidth.ReLUFaceOrientation
open scoped Topology
namespace CircleFiniteWidth.ReLUFaceObserved

theorem representative_step {N m : ℕ} {y : Fin N → ℝ} {τ T : ℝ} {s : ℝ → State m}
    {g : ℝ → Fin N → Fin m → ℝ} (ht : 0 ≤ T)
    (F : IsFlow (circleInput N) y (widthScale m) τ T s) (hg : ReLUProjectedDrift.Represents y τ s g) :
    ∀ᵐ t : ℝ,t∈uIcc 0 T → (∀ l n,Admissible (pre (s t) n (circleInput N l)) (g t l n)) ∧
      ∀ k, HasDerivAt (fun u => s u k) (velocity τ (fun l => row (widthScale m) (s t) (circleInput N l) (g t l))
        (residual (circleInput N) y (widthScale m) (s t)) k) t := by
  have diff := ae_all_iff.mpr (fun k : Coord m => (F.ac k).ae_differentiableAt)
  filter_upwards [hg,diff,volume.ae_ne (0:ℝ)] with t hh hd ne hm
  have tm : 0<t := lt_of_le_of_ne ((uIcc_of_le ht) ▸ hm).1 ne.symm
  obtain ⟨ag,speed⟩ := hh tm
  exact ⟨ag,fun k => ((hd k hm).hasDerivAt).congr_deriv (congrFun speed k)⟩

private theorem shared_projection {L : ℕ} (z : Sample L) (j : Fin L) (a : ℝ) (x : ℝ×ℝ) :
    pre (initial z) (particleBySign j a true) x=pre (initial z) (particleBySign j a false) x := by
  have h (b : Bool) := congrArg (fun p : MirrorParity.Param => p.2) (particle_initial z j (mirrorBySign a b))
  have same := (h true).trans (h false).symm
  change ((initial z (particleBySign j a true,1),initial z (particleBySign j a true,2)) : ℝ×ℝ)=
    (initial z (particleBySign j a false,1),initial z (particleBySign j a false,2)) at same
  unfold pre
  exact congrArg (fun p : ℝ×ℝ => x.1*p.1+x.2*p.2) same

theorem physical_bound {N L : ℕ} (hn : 3 ≤ N) (ho : Odd N) (i : Fin N) (β : ℝ) (q : Bool)
    {T ρ E : ℝ} (ht : 0 ≤ T) {Z : Trajectories L} (P : Physical (target N β) Z) (z : Sample L) (j : Fin L)
    {p : Marks} (hm : mark (angle N i) z j=p) (ha : p.1.1≠0)
    (g : ℝ → Fin N → Fin (L+L) → ℝ) (mg : Measurable g)
    (hg : ReLUProjectedDrift.Represents (target N β) (SmoothBias.rate q) (Z q z) g)
    (tube : ∀ t∈uIcc 0 T,Tube ρ (initial z) (Z q z t))
    (off : ∀ l,l≠i → max (ρ*length (initial z) (particleBySign j p.1.1 false))
      |pre (initial z) (particleBySign j p.1.1 false) (circleInput N i)| < |pre (initial z) (particleBySign j p.1.1 false) (circleInput N l)|)
    (err : ∀ t∈uIcc 0 T, (ρ*length (initial z) (particleBySign j p.1.1 false)/|p.1.1|)*
      ‖residual (circleInput N) (target N β) (widthScale (L+L)) (Z q z t)‖+
        ‖residual (circleInput N) (target N β) (widthScale (L+L)) (Z q z t)-raw N (SmoothBias.rate q) β t‖ ≤ E) :
    |score i β q T g z j-ReLUFaceLabelLimit.orbit N (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q))
      (shape N β i) (center N β i (decide (0<p.1.2))) T (p.2/(SmoothBias.rate q*|p.1.1|))
      (|ReLUFaceSampleWindows.orbit i q Z z j p.1.1 false T|) (|ReLUFaceSampleWindows.orbit i q Z z j p.1.1 true T|)| ≤ E*T := by
  let τ := SmoothBias.rate q
  let d := decide (0<p.1.2)
  let jp := particleBySign j p.1.1 false
  let jm := particleBySign j p.1.1 true
  let g₀ := fun k => actualGate (pre (initial z) jp (circleInput N k))
  let u := fun t => ReLUFacePrimitive.ambient (circleInput N) i g₀ (raw N τ β t)
  let v := fun t => -raw N τ β t i/N
  have eu (t : ℝ) : u t=left N β q i d t := by
    have same : ReLUFacePrimitive.ambient (circleInput N) i g₀ (raw N τ β t)=
        ReLUFacePrimitive.ambient (circleInput N) i (tangentGate i d) (raw N τ β t) := by
      unfold ReLUFacePrimitive.ambient
      congr 2
      exact Finset.sum_congr rfl fun l hl => by rw [show g₀ l=tangentGate i d l from off_orientation i z j _ hm off l (Finset.ne_of_mem_erase hl)]
    exact same.trans (physical_sides hn ho τ β t i d).1
  have ev (t : ℝ) : v t=self N β q i t := by unfold v self selfVelocity shape raw;ring
  have eg : g₀ i=initGate p.2 := by rw [←hm];exact initial_gate i z j _
  have ri (t : ℝ) : integrand i β q g z j t = projectedFace (u t) (v t)
      (g t i jp+g t i jm-2*g₀ i) ((g t i jp)^2+(g t i jm)^2-2*(g₀ i)^2) := by
    simpa only [eu,ev,eg] using integrand_sorted i β q g z j hm t
  have range : ∀ᵐ t ∂volume.restrict (Ioc 0 T),∀ l n,g t l n∈Icc (0:ℝ) 1 := by
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hs ht'
    exact fun l n => ⟨((hs ht'.1).1 l n).1,((hs ht'.1).1 l n).2.1⟩
  have ii := integrand_integrable i β q g z j ht mg range
  let ε := widthScale (L+L)
  have he : 0<ε := by have hz := (Nat.zero_le j.val).trans_lt j.isLt;unfold ε widthScale;positivity
  have pa : Z q z 0 (jp,0)=|p.1.1| := by rw [P.initial];simpa only [Bool.false_eq_true,ite_false,one_mul] using signed_readout i z j false hm
  have ma : Z q z 0 (jm,0)= -|p.1.1| := by rw [P.initial];simpa only [ite_true,neg_one_mul] using signed_readout i z j true hm
  have len : length (Z q z 0) jm=length (Z q z 0) jp := by
    rw [P.initial]; exact (marked_length i z j (mirrorBySign p.1.1 true) hm).trans (marked_length i z j (mirrorBySign p.1.1 false) hm).symm
  have F := P.flow q z T ht
  have eq := ReLUFacePrimitive.physical_pair_primitive he (SmoothBias.rate_pos q) ht F i jp jm
    (pa ▸ abs_pos.mpr ha) (ma.trans (congrArg Neg.neg pa.symm))
    (fun l => by rw [P.initial];exact shared_projection z j _ _) len (by rw [node_dot,sub_self,cos_zero])
    grid_unit (fun l => by rw [node_dot];exact abs_cos_le_one _)
    (fun t ht' => (P.initial q z).symm ▸ tube t ht') (fun l hl => (P.initial q z).symm ▸ (le_max_left _ _).trans_lt (off l hl))
    (raw N τ β) g (representative_step ht F hg) (by simpa only [pa,P.initial] using err)
  have iu : IntervalIntegrable (fun t => u t+v t*(g₀ i)) volume 0 T := by
    simp only [eu,ev]
    apply Continuous.intervalIntegrable;unfold left self leftV selfVelocity decay;fun_prop
  have ek : (fun t => integrand i β q g z j t)=fun t => projectedFace (u t) (v t)
      (g t i jp+g t i jm-2*g₀ i) ((g t i jp)^2+(g t i jm)^2-2*(g₀ i)^2) := funext ri
  change _ → _ → _ at eq
  simp only [P.initial] at eq
  have base := eq iu (ek ▸ ii)
  change |(∫ t in (0:ℝ)..T,projectedFace (u t) (v t) _ _)-((2*g₀ i-1)*(∫ t in (0:ℝ)..T,u t+v t*(g₀ i))-
    (|pre (Z q z T) jp (circleInput N i)/(ε*τ*initial z (jp,0))|-|pre (Z q z T) jm (circleInput N i)/(ε*τ*initial z (jp,0))|)/2)| ≤ _ at base
  change |(∫ t in (0:ℝ)..T, integrand i β q g z j t)-_| ≤ _
  rw [ek]
  rw [show initial z (jp,0)=|p.1.1| from (P.initial q z) ▸ pa] at base
  have eg' : actualGate (pre (initial z) jp (circleInput N i))=initGate p.2 := eg
  simpa only [eg',ReLUFaceLabelLimit.orbit,ReLUFaceSampleWindows.orbit,normalCoord,P.initial,
    signed_abs i z j false hm,signed_abs i z j true hm,eu,ev,eg,init_normal_gate (SmoothBias.rate_pos q) p ha] using base

open ReLUTypicalResidual ReLUMirroredLocalization ReLUUniformTracking ReLUFaceSampleWindows

/-- On every good sequence with the distinguished rescaled mark fixed, the actual
unmasked gate score differs from the two physical endpoint moduli by a vanishing
quantity. The derivation applies to Borel representatives of every selected flow. -/
theorem typical_bound {N : ℕ} [NeZero N] (hn : 3 ≤ N) (ho : Odd N) (i : Fin N) (β : ℝ) (q : Bool)
    (T : ℝ) (ht : 0 ≤ T) (w : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (Z : (k : ℕ) → Trajectories (w k)) (P : ∀ k,Physical (target N β) (Z k))
    (z : (k : ℕ) → Sample (w k)) (good : ∀ k,z k∈typicalSet (target N β) (w k))
    (j : (k : ℕ) → Fin (w k)) {p : Marks} (marked : ∀ k,mark (angle N i) (z k) (j k)=p)
    (ha : p.1.1≠0) (hb : p.1.2≠0)
    (g : (k : ℕ) → ℝ → Fin N → Fin (w k+w k) → ℝ) (mg : ∀ k,Measurable (g k))
    (hg : ∀ k,ReLUProjectedDrift.Represents (target N β) (SmoothBias.rate q) (Z k q (z k)) (g k)) :
    ∃ E : ℕ → ℝ,Tendsto E atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      |score i β q T (g k) (z k) (j k)-ReLUFaceLabelLimit.orbit N (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q))
        (shape N β i) (center N β i (decide (0<p.1.2))) T (p.2/(SmoothBias.rate q*|p.1.1|))
        (|ReLUFaceSampleWindows.orbit i q (Z k) (z k) (j k) p.1.1 false T|)
        (|ReLUFaceSampleWindows.orbit i q (Z k) (z k) (j k) p.1.1 true T|)| ≤ E k*T := by
  let y := target N β
  let E := fun k => radius y (w k)*√(p.1.1^2+p.1.2^2+(physicalScale (w k)*p.2)^2)/|p.1.1| *
    (√N*initialSize y)+gamma N β (w k)
  have hR : 0 ≤ initialSize y := norm_nonneg _
  have rho : Tendsto (fun k => radius y (w k)) atTop (𝓝 0) :=
    (show Tendsto (radius y) atTop (𝓝 0) from tendsto_const_nhds.div_atTop widthRoot_infty).comp hw
  have e0 : Tendsto E atTop (𝓝 0) := by
    simpa only [E,Function.comp_apply,zero_mul,zero_div,zero_add] using
      ((((rho.mul (marked_length_limit w hw p)).div_const |p.1.1|).mul_const (√N*initialSize y)).add ((gamma_zero N β).comp hw))
  refine ⟨E,e0,?_⟩
  have outside := other_nodes ho i w hw z j marked hb _ rho (mirrorBySign p.1.1 false)
  filter_upwards [hw.eventually (typical_localization hn ho y),hw.eventually (raw_bounds hn ho β),outside] with k loc rawBound off
  apply physical_bound hn ho i β q ht (P k) (z k) (j k) (marked k) ha (g k) (mg k) (hg k)
    (fun t h => (P k).initial q (z k) ▸ (loc (Z k) (P k) (z k) (good k) q T ht).tube t (by simpa only [uIcc_of_le ht] using h)) off
  intro t hm
  have h := rawBound (Z k) (P k) (z k) (good k) q t (show 0 ≤ t from ((uIcc_of_le ht) ▸ hm).1)
  have hn' : (0:ℝ) ≤ radius y (w k) := by
    have H := contraction_pos (NeZero.pos N)
    unfold radius radiusFactor;positivity
  have b := mul_le_mul_of_nonneg_left h.1 (div_nonneg (mul_nonneg hn'
    (sqrt_nonneg (p.1.1^2+p.1.2^2+(physicalScale (w k)*p.2)^2))) (abs_nonneg p.1.1))
  have len : length (initial (z k)) (particleBySign (j k) p.1.1 false) = √(p.1.1^2+p.1.2^2+(physicalScale (w k)*p.2)^2) := marked_length i (z k) (j k) _ (marked k)
  rw [len]
  exact add_le_add b h.2

end CircleFiniteWidth.ReLUFaceObserved
