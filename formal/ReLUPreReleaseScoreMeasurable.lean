module
public import ReLUPreReleaseScores
import all SmoothReadout
import all SmoothNetworkExistence
import all ReLUTubeProbability
import all ReLUBulkExpectation
import all CircleTangentDrift
import all CircleFlowPath
import Mathlib.Tactic

/-! Seed and time measurability for the oriented projected scores. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter CircleFlowPath CircleTangentDrift MirrorParity
namespace CircleFiniteWidth.ReLUPreReleaseReduction
open ReLUPreRelease ReLUPreReleaseFaces ReLUExperiment ReLUMirroredLocalization ReLULocalization
open ReLUFaceSamples ReLUBulkExpectation

theorem score_density_measurable {L : ℕ} (i : Fin 3) (d : Bool) (j : Fin L)
    {G : Sample L × ℝ → Fin 3 → Fin (L+L) → ℝ} (mg : Measurable G) :
    Measurable (fun p : Sample L × ℝ => scoreDensity i d p.1 j (G p) p.2) := by
  classical
  let z := fun p : Sample L × ℝ => p.1
  have mj : Measurable (fun p : Sample L × ℝ => (z p) j) := (measurable_pi_apply j).comp measurable_fst
  have ms : Measurable (fun p : Sample L × ℝ => initial (z p)) :=
    ((SmoothNetworkExistence.mirror_continuous L).measurable.comp (SmoothReadout.sampleEquiv L).symm.measurable).comp measurable_fst
  have select (u : Fin 3) (l : Fin (L+L)) : Measurable (fun p => G p u l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply u).comp mg)
  have mInit (u : Fin 3) (l : Fin (L+L)) : Measurable (fun p => startGates (N:=3) (initial (z p)) u l) := by
    change Measurable (fun p => if 0<pre (initial (z p)) l (circleInput 3 u) then (1:ℝ) else 0)
    apply Measurable.ite _ measurable_const measurable_const
    unfold pre
    exact measurableSet_lt measurable_const
      ((((measurable_pi_apply _).comp ms).const_mul _).add (((measurable_pi_apply _).comp ms).const_mul _))
  have selectBySign (f : Sample L × ℝ → Fin (L+L) → ℝ) (hf : ∀ l,Measurable (fun p => f p l)) :
      Measurable (fun p => f p (particleBySign j ((z p) j).1 (!d))) := by
    have hh : MeasurableSet {p : Sample L × ℝ | 0<((z p) j).1} := measurableSet_lt measurable_const mj.fst
    convert (hf (particle j (!d))).ite hh (hf (particle j (!(!d)))) using 1
    · ext p
      by_cases b : 0<((z p) j).1 <;> simp [particleBySign,mirrorBySign,b]
    · infer_instance
  have mc (f : Sample L × ℝ → Fin 3 → ℝ) (hf : ∀ l,Measurable (fun p => f p l)) :
      Measurable (fun p => contrastGate (f p) p.2) := by
    have hR (k : Fin 3) : Measurable (fun p : Sample L × ℝ => r k p.2) := by
      unfold r ReLUResonance.modes;fun_prop
    unfold contrastGate rowAction
    fun_prop
  have u (k : Fin 3) : MeasurableSet {p : Sample L × ℝ | k∈marked (circleInput 3) (radius target L) ((z p) j)} := by
    simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and]
    change MeasurableSet ((fun p : Sample L × ℝ => z p j) ⁻¹' ReLUTubeProbability.tube _ _)
    exact
      (ReLUTubeProbability.measurable_tube (radius target L) (circleInput 3 k)).preimage mj
  have mU : MeasurableSet {p : Sample L × ℝ | marked (circleInput 3) (radius target L) ((z p) j)={i}} := by
    have eq : {p : Sample L × ℝ | marked (circleInput 3) (radius target L) ((z p) j)={i}} =
        ⋂ k : Fin 3, if k=i then {p | k∈marked (circleInput 3) (radius target L) ((z p) j)}
          else {p | k∉marked (circleInput 3) (radius target L) ((z p) j)} := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      constructor
      · intro h k;by_cases hk : k=i <;> simp [hk,h]
      · intro h;ext k;by_cases hk : k=i <;> simpa [hk] using (h k)
    rw [eq]
    exact MeasurableSet.iInter fun k => by split <;> first | exact u k | exact (u k).compl
  exact Measurable.ite mU
    ((mc _ (fun k => selectBySign _ (select k))).sub (mc _ (fun k => selectBySign _ (mInit k)))) measurable_const

theorem score_measurable {L : ℕ} (i : Fin 3) (d : Bool) (j : Fin L)
    {G : Sample L × ℝ → Fin 3 → Fin (L+L) → ℝ} (mg : Measurable G) :
    Measurable (fun z => score i d z j (fun t => G (z,t))) := by
  have T0 : 0 ≤ T := (ReLUResonance.time_pos ReLUResonance.rate_orders.1).le
  simp only [score,intervalIntegral.integral_of_le T0]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 T))
    (f:=fun p : Sample L × ℝ => W p.2*scoreDensity i d p.1 j (G p) p.2)
  have hW : Continuous W := by unfold W;fun_prop
  exact ((hW.measurable.comp measurable_snd).mul (score_density_measurable i d j mg)).stronglyMeasurable

end CircleFiniteWidth.ReLUPreReleaseReduction
