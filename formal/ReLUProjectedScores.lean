module
public import ReLUScoreContraction
public import ReLUPopulationReplacement
import all ReLUGridMean
import all ReLUScoreContraction
import all ReLUFaceObserved
import all ReLUExperiment
import all ReLUTypicalResidual
import all KappaPositive
import all ReLUTargetModes
import all ReLUMirroredLocalization
import all ReLULocalization
import all ReLUUniformTracking
import all ReLUMarkedConvergence
import all ReLUFaceSamples
import all ReLUGridExpansion
import all ReLUBulkExpectation
import all CircleTangentDrift
import all CircleFlowPath
import all SmoothStaticTaylor
import Mathlib.Tactic

/-! The physical uniform-row Gram contraction as the sum of the unsorted,
unmasked gate scores. Scaled L¹ error vanishes on every finite time prefix. -/
@[expose] public section
noncomputable section
open Classical Real MeasureTheory Filter Set MirrorParity CircleFlowPath CircleTangentDrift CircleFiniteMesh
open scoped Topology
namespace CircleFiniteWidth.ReLUProjectedScores
open ReLUBulkExpectation ReLUGridExpansion ReLUGridMean ReLUScoreContraction ReLUFaceObserved ReLUFaceSamples
open ReLUTubeMeasure ReLUExperiment ReLUProjectedDrift ReLULocalization ReLUMirroredLocalization ReLUUniformTracking
open ReLUPopulationReplacement ReLUTargetModes ReLUTypicalResidual SmoothCoercivity

/-- Neuron and node score at physical time, prior to the uniform row factor
weight/N. Its integral is the average of weightedScore over L original Gaussians. -/
def scoreAverage {N L : ℕ} (β : ℝ) (q : Bool) (z : Sample L) (g : ℝ→Fin N→Fin (L+L)→ℝ) (t : ℝ) :=
  (∑ j : Fin L, ∑ i : Fin N, (SmoothBias.rate q*(z j).1^2/2)*integrand i β q g z j t)/(L:ℝ)

def gramDensity {N m : ℕ} [NeZero N] (β : ℝ) (q : Bool) (s v : State m) (g : Fin N→Fin m→ℝ) (t : ℝ) :=
  populationProjection N q ((gramOp (gridGram (SmoothBias.rate q) v g)-initialOp (N:=N) (SmoothBias.rate q) s : ReLULocalization.Op N)
    (rmsCoordinates (raw N (SmoothBias.rate q) β t)))

theorem row_contract {N : ℕ} (hn : 0<N) (w : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (r : Fin N→ℝ) :
    rowOp (fun _ => w) (gramOp A (rmsCoordinates r))=(w/N)*contract A r := by
  have n : (0:ℝ)<N := Nat.cast_pos.mpr hn
  have sq := sq_sqrt n.le
  rw [rowOp_apply]
  simp_rw [gramOp_apply]
  have eq (u : Fin N) : (∑ v, A u v*(rmsCoordinates r) v)=(∑ v, A u v*r v)/sqrt N := by
    change (∑ v, A u v*(r v/sqrt N))=_
    simp only [mul_div_assoc,Finset.sum_div]
  simp_rw [eq]
  unfold contract
  simp only [mul_div_assoc,←Finset.sum_div,←Finset.mul_sum]
  field_simp [n.ne',(sqrt_pos.mpr n).ne']
  linear_combination -(w*(∑ u,∑ v,A u v*r v))*sq

private theorem contract_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι→Fin N→Fin N→ℝ) (r : Fin N→ℝ) :
    contract (fun u v => ∑ j∈s, f j u v) r=∑ j∈s, contract (f j) r := by
  induction s using Finset.induction_on with
  | empty => simp [contract]
  | insert i s hi ih => simp only [Finset.sum_insert hi,contract_add,ih]

private theorem contract_bound {N : ℕ} (hn : 0<N) (A : Fin N→Fin N→ℝ) (r : Fin N→ℝ) {B : ℝ}
    (hb : 0≤B) (h : ∀ u v, |A u v|≤B) : |contract A r|≤N*B*‖r‖ := by
  have each (u v) : |A u v*r v|≤B*‖r‖ := by rw [abs_mul];exact mul_le_mul (h u v) (norm_le_pi_norm r v) (abs_nonneg _) hb
  have single (u) := (Finset.abs_sum_le_sum_abs (fun v => A u v*r v) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun v _ => each u v))
  have sum := (Finset.abs_sum_le_sum_abs (fun u => ∑ v,A u v*r v) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun u _ => single u))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  rw [contract,abs_div,show |(N:ℝ)|=(N:ℝ) from abs_of_nonneg (Nat.cast_nonneg N),div_le_iff₀ (Nat.cast_pos.mpr hn)]
  exact sum.trans_eq (by ring)

private theorem retained_score {N L : ℕ} (hn : 3≤N) (ho : Odd N) (hL : 0 < L) (β : ℝ) (q : Bool)
    (z : Sample L) (v : State (L+L)) (g : ℝ→Fin N→Fin (L+L)→ℝ) (t ρ : ℝ) (ad : gridGates v (g t))
    (tube : Tube ρ (initial z) v) :
    let τ := SmoothBias.rate q
    let r := raw N τ β t
    let table := fun u l => retainedEntry u l τ ρ (initial z) (g t)
    |contract table r-scoreAverage β q z g t|≤5*(N:ℝ)*|τ| *‖r‖*CircleSmoothStatic.empirical (doubleCost (circleInput N) ρ) z := by
  intro τ r table
  let f := fun j u l => ReLUGridExpansion.retained (circleInput N) ρ τ (initial z) u l (g t) (startGates (initial z)) j
  let F := fun j : Fin L => contract (f (particle j false)) r+contract (f (particle j true)) r
  let D := fun j : Fin L => τ*(z j).1^2*∑ i, integrand i β q g z j t
  have n : (0:ℝ)<L := Nat.cast_pos.mpr hL
  have norm : (L:ℝ)+L≠0 := (add_pos n n).ne'
  have e : table=fun u l => ((L:ℝ)+L)⁻¹*(∑ j : Fin L, (f (particle j false) u l+f (particle j true) u l)) := by
    funext u l;dsimp only [table,retainedEntry]
    rw [Nat.cast_add,div_eq_inv_mul,Fin.sum_univ_add,←Finset.sum_add_distrib];rfl
  have c : contract table r=(∑ j : Fin L, F j)/(L+L:ℝ) := by
    rw [e,contract_mul,contract_sum,div_eq_inv_mul]
    simp only [contract_add,F]
  have s : scoreAverage β q z g t=(∑ j : Fin L,D j)/(L+L:ℝ) := by
    unfold scoreAverage D
    simp only [←Finset.mul_sum]
    rw [div_eq_div_iff n.ne' norm,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have each (j) := pair_score hn ho β q g z j t ρ v ad tube
  change ∀ j, |F j-D j|≤(5*(N:ℝ)*|τ| *‖r‖)*doubleCost (circleInput N) ρ (z j) at each
  rw [c,s,←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_pos (add_pos n n)]
  have b := (Finset.abs_sum_le_sum_abs (fun j => F j-D j) Finset.univ).trans (Finset.sum_le_sum (fun j _ => each j))
  rw [←Finset.mul_sum] at b
  apply (div_le_div_of_nonneg_right b (add_pos n n).le).trans
  rw [mul_div_assoc]
  change _ ≤ 5*(N:ℝ)*|τ| *‖r‖*((L:ℝ)⁻¹*(∑ i,doubleCost (circleInput N) ρ (z i)))
  rw [←div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ => positiveDouble _ _ _) n (by linarith)) (by positivity)

/-- Deterministic contraction estimate using the positive empirical error
envelopes. -/
theorem contraction_error (n : ℕ) (hn : 3≤n+1) (ho : Odd (n+1)) {L : ℕ} (hL : 0 < L) (β : ℝ) (q : Bool)
    (z : Sample L) (v : State (L+L)) (g : ℝ→Fin (n+1)→Fin (L+L)→ℝ) (t ρ : ℝ) (ad : gridGates v (g t))
    (tube : Tube ρ (initial z) v) {J : ℝ} (jpos : 0≤J)
    (bound : ∀ u l : Fin (n+1), |gridError u l (SmoothBias.rate q) ρ (initial z) v (g t)|≤J) :
    let τ := SmoothBias.rate q
    let w := CircleSpectrum.weight τ n
    let N := (n+1:ℕ)
    let r := raw N τ β t
    |gramDensity β q (initial z) v (g t) t-(w/N)*scoreAverage β q z g t|≤
      |w/N| *((N:ℝ)*J*‖r‖+5*N*|τ| *‖r‖*CircleSmoothStatic.empirical (doubleCost (circleInput N) ρ) z) := by
  intro τ w N r
  let A := gridGram τ v (g t)-gridGram τ (initial z) (startGates (initial z))
  let D := fun u l => retainedEntry u l τ ρ (initial z) (g t)
  let E := fun u l => gridError u l τ ρ (initial z) v (g t)
  have eq : A=fun u l => E u l+D u l := by ext u l;exact (sub_add_cancel _ _).symm
  have trueRow : gramDensity β q (initial z) v (g t) t=(w/N)*contract A r := by
    rw [gramDensity,projection_uniform n hn ho]
    change rowOp _ ((gramOp (gridGram τ v (g t))-gramOp (gridGram τ (initial z) (startGates (N:=n+1) (initial z))) : ReLULocalization.Op (n+1)) (rmsCoordinates r))=_
    rw [←gramOp_sub];exact row_contract (by omega) _ _ _
  rw [trueRow,←mul_sub,abs_mul,eq,contract_add,add_sub_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add (contract_bound (by omega) E r jpos bound)
    (retained_score hn ho hL β q z v g t ρ ad tube))

/-- Uniform physical row replacement on a finite window. The unmasked score
can use any compatible live gates of the physical branches. -/
theorem prefix_mean (n : ℕ) (hn : 3≤n+1) (ho : Odd (n+1)) (β H : ℝ) (hH : 0≤H) (q : Bool)
    (Z : (L : ℕ)→Trajectories L) (P : ∀L, Physical (target (n+1) β) (Z L))
    (g : (L : ℕ)→Sample L→ℝ→Fin (n+1)→Fin (L+L)→ℝ)
    (rep : ∀ L z, z∈typicalSet (target (n+1) β) L →
      Represents (target (n+1) β) (SmoothBias.rate q) (Z L q z) (g L z)) :
    Tendsto (fun L : ℕ => sqrt (2*(L:ℝ))*
      (∫ z in typicalSet (target (n+1) β) L, ∫ t in Ioc 0 H,
        |gramDensity β q (initial z) (Z L q z t) (g L z t) t-
          (CircleSpectrum.weight (SmoothBias.rate q) n/(n+1:ℕ))*scoreAverage β q z (g L z) t|
          ∂volume ∂law L)) atTop (𝓝 0) := by
  let N := n+1
  let τ := SmoothBias.rate q
  let y := target N β
  let w := CircleSpectrum.weight τ n
  have cr : Continuous (fun t => raw N τ β t) := continuous_pi (fun i => by unfold raw CircleKappa.decay;fun_prop)
  obtain ⟨v,hv,maxi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hH) cr.norm.continuousOn
  let M := ‖raw N τ β v‖
  let B := |w/N| *(6*N*M)
  have hB : 0≤B := by dsimp [B,M];positivity
  obtain ⟨D,hD,allcap⟩ := prefix_majorant hn ho β H hH q
  have upper := scale_limits.2.1.const_mul (H*B*D)
  rw [mul_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun L => mul_nonneg (sqrt_nonneg _) (integral_nonneg fun _ =>
      integral_nonneg fun _ => abs_nonneg _)
  filter_upwards [allcap,typical_localization hn ho y,eventually_gt_atTop (0:ℕ)] with L hp loc hL
  obtain ⟨cap,cn,ci,cm,cd,cg⟩ := hp
  let err := fun (z : Sample L) (t : ℝ) => |gramDensity β q (initial z) (Z L q z t) (g L z t) t-
      (w/N)*scoreAverage β q z (g L z) t|
  have point : ∀ᵐ z ∂(law L).restrict (typicalSet y L), (∫ t in Ioc 0 H, err z t)≤(H*B)*cap z := by
    filter_upwards [ae_restrict_mem (typicalSet_measurable y hL)] with z hz
    have per : ∀ᵐ t ∂volume.restrict (Ioc 0 H), err z t≤B*cap z := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,ae_restrict_of_ae (rep L z hz)] with t ht hg
      have tt : t∈Icc 0 H := ⟨ht.1.le,ht.2⟩
      have tb := (loc (Z L) (P L) z hz q t ht.1.le).tube t ⟨ht.1.le,le_rfl⟩
      rw [(P L).initial q z] at tb
      have b := contraction_error n hn ho hL β q z (Z L q z t) (g L z) t _ (hg ht.1).1 tb (cn z)
        (cg (Z L) (P L) z hz t tt (g L z t) (hg ht.1).1)
      let r := raw N τ β t
      have rm : ‖r‖≤M := maxi tt
      have c1 := mul_le_mul_of_nonneg_left rm (mul_nonneg (Nat.cast_nonneg N) (cn z))
      have c2 := mul_le_mul (cd z) rm (norm_nonneg _) (cn z)
      have c3 := mul_le_mul_of_nonneg_left c2 (show 0≤5*(N:ℝ) by positivity)
      apply b.trans
      calc
        _ ≤ |w/N| * (6*N*M*cap z) := mul_le_mul_of_nonneg_left (by linarith only [c1,c3]) (abs_nonneg _)
        _ = B*cap z := by ring
    have bound := integral_mono_of_nonneg (μ:=volume.restrict (Ioc 0 H))
      (ae_of_all _ (fun t => show 0≤err z t from abs_nonneg _)) (integrable_const (B*cap z)) per
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hH,sub_zero,smul_eq_mul] at bound
    exact bound.trans_eq (by ring)
  have pc : 0≤H*B := mul_nonneg hH hB
  have b := integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg (fun t => show 0≤err z t from abs_nonneg _))
    ((ci.const_mul (H*B)).restrict) point
  have all := setIntegral_le_integral (s:=typicalSet y L) (ci.const_mul (H*B))
    (ae_of_all _ fun z => mul_nonneg pc (cn z))
  have fin := b.trans all
  rw [integral_const_mul] at fin
  apply (mul_le_mul_of_nonneg_left (fin.trans (mul_le_mul_of_nonneg_left cm pc)) (sqrt_nonneg _)).trans_eq
  have nn : sqrt (2*(L:ℝ))≠0 := by positivity
  unfold physicalScale
  field_simp

end CircleFiniteWidth.ReLUProjectedScores
