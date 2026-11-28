module
public import ReLURadialAtom
import all ReLUBulk
import all MirrorDrift
import all MirrorParity
import all CircleFlowPath
import all CircleTangentDrift
import all ReLURadialMajorant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-! Second-order cancellation of the physical angular row on compact
regular sets. The constants are uniform over every training sign pattern and
both mirrored neurons. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter MirrorParity CircleFlowPath
open scoped Topology
open CircleFiniteWidth.ReLUTubeProbability CircleFiniteWidth.ReLURadialAtom
namespace CircleFiniteWidth.ReLURadialBulk

def annulus (B d : ℝ) := Metric.closedBall (0:Param) B ∩ {p : Param | d≤hiddenRadius p.2}

private theorem annulus_compact (B d : ℝ) : IsCompact (annulus B d) :=
  (isCompact_closedBall (0:Param) B).inter_right
    (isClosed_le continuous_const (by unfold hiddenRadius;fun_prop))

private def direction {N : ℕ} (K : Param→ℝ) (τ : ℝ) (X : Fin N→Site) (r : Fin N→ℝ) (p : Param) :=
  fderiv ℝ K p (field τ r X p)

private theorem direction_parity {N : ℕ} {K : Param→ℝ} (τ : ℝ) (X : Fin N→Site) (r : Fin N→ℝ)
    (p : Param) (hk : ∀ q, K (reflect q)=K q) (h : DifferentiableAt ℝ K (reflect p)) :
    direction K τ X r (reflect p) = -direction K τ X r p := by
  have d := (h.hasFDerivAt.comp p reflect.hasFDerivAt).fderiv
  rw [show K ∘ reflect=K from funext hk] at d
  have v := DFunLike.congr_fun d (field τ r X p)
  simpa only [direction,field_reflect,map_neg,ContinuousLinearMap.comp_apply,neg_inj] using v.symm

private theorem direction_smul {N : ℕ} (K : Param→ℝ) (τ h : ℝ) (X : Fin N→Site) (r : Fin N→ℝ) (p : Param) :
    direction K τ X (h • r) p = h*direction K τ X r p := by
  have eq : field τ (h • r) X p = h • field τ r X p := by
    ext <;> simp only [field,Pi.smul_apply,smul_eq_mul,Prod.smul_fst,Prod.smul_snd,mul_assoc,←Finset.mul_sum] <;> ring
  rw [direction,direction,eq,map_smul,smul_eq_mul]

private theorem compact_direction {N : ℕ} (K : Param→ℝ) (S : Set Param) (hS : IsCompact S)
    (hk : ∀ p∈S, ContDiffAt ℝ 2 K p) (τ : ℝ) (X : Fin N→Site) :
    ∃ C : NNReal, ∀ (r : Fin N→ℝ), ∀ p∈S, ∀ q∈S,
      |direction K τ X r p-direction K τ X r q|≤C*‖r‖*‖p-q‖ := by
  let W := Metric.closedBall (0:Fin N→ℝ) 1 ×ˢ S
  let D := fun w : (Fin N→ℝ) × Param => direction K τ X w.1 w.2
  have hc : IsCompact W := (isCompact_closedBall _ _).prod hS
  have smooth (w) (hw : w∈W) : ContDiffAt ℝ 1 D w :=
    (((hk _ hw.2).fderiv_right (by decide : (1:WithTop ℕ∞)+1≤2)).comp w contDiffAt_snd).clm_apply
      (field_contDiff_one τ X).contDiffAt
  have local' : LocallyLipschitzOn W D := by
    intro w hw
    obtain ⟨C,t,ht,hC⟩ := (smooth w hw).exists_lipschitzOnWith
    exact ⟨C,t,nhdsWithin_le_nhds ht,hC⟩
  obtain ⟨C,hC⟩ := local'.exists_lipschitzOnWith_of_compact hc
  refine ⟨C,fun r p hp q hq => ?_⟩
  let R := ‖r‖⁻¹ • r
  have ball : R∈Metric.closedBall (0:Fin N→ℝ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    by_cases hz : r=0
    · simp [R,hz]
    · simp [R,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have res : ‖r‖ • R = r := by
    by_cases hz : r=0
    · simp [R,hz]
    · simp [R,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have a := hC.dist_le_mul (R,p) (show (R,p)∈W from ⟨ball,hp⟩) (R,q) (show (R,q)∈W from ⟨ball,hq⟩)
  change |D (R,p)-D (R,q)| ≤ C * max (dist R R) (dist p q) at a
  rw [dist_self,max_eq_right (dist_nonneg),dist_eq_norm] at a
  have eq (v : Param) : direction K τ X r v=‖r‖*direction K τ X R v := by
    conv_lhs => rw [←res]
    exact direction_smul _ _ _ _ _ _
  rw [eq p,eq q,←mul_sub,abs_mul,abs_of_nonneg (norm_nonneg r)]
  exact (mul_le_mul_of_nonneg_left a (norm_nonneg r)).trans_eq (by ring)

private theorem compact_pair {N : ℕ} (K : Param→ℝ) (S : Set Param)
    (hk : ∀ p∈S, ContDiffAt ℝ 2 K p) (even : ∀ p, K (reflect p)=K p)
    (τ : ℝ) (X : Fin N→Site) {T C ε h : ℝ} (ht : 0≤T) (hC : 0≤C)
    (bound : ∀ (r : Fin N→ℝ), ∀ p∈S, ∀ q∈S, |direction K τ X r p-direction K τ X r q|≤C*‖r‖*‖p-q‖)
    (r : ℝ→Fin N→ℝ) (rc : ContinuousOn r (Icc 0 T)) (P M : ℝ→Param)
    (odeP : ∀ t∈Icc 0 T, HasDerivAt P (ε • field τ (r t) X (P t)) t)
    (odeM : ∀ t∈Icc 0 T, HasDerivAt M (ε • field τ (r t) X (M t)) t)
    (start : M 0=reflect (P 0))
    (hp : ∀ t∈Icc 0 T, P t∈S ∧ ‖P t-P 0‖≤h)
    (hm : ∀ t∈Icc 0 T, M t∈S ∧ ‖M t-M 0‖≤h) :
    |(K (P T)+K (M T))-(K (P 0)+K (M 0))|≤2*C*|ε| *h*residualArea r T := by
  let D := direction K τ X
  let V := fun t => ε*(D (r t) (P t)+D (r t) (M t))
  let H := fun t => K (P t)+K (M t)
  have h0 : (0:ℝ)∈Icc 0 T := ⟨le_rfl,ht⟩
  have od (t) (t' : t∈Icc 0 T) : HasDerivAt H (V t) t := by
    have p := ((hk _ (hp t t').1).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (odeP t t')
    have m := ((hk _ (hm t t').1).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (odeM t t')
    simpa only [H,V,D,direction,Pi.add_def,Function.comp_def,map_smul,smul_eq_mul,mul_add] using! p.add m
  have continuous_leg (A : ℝ→Param) (inA : ∀ t∈Icc 0 T, A t∈S)
      (odA : ∀ t∈Icc 0 T, HasDerivAt A (ε • field τ (r t) X (A t)) t) :
      ContinuousOn (fun t => D (r t) (A t)) (Icc 0 T) := by
    intro t h
    have cA : ContinuousWithinAt A (Icc 0 T) t := (odA t h).continuousAt.continuousWithinAt
    have h₁ := ((hk _ (inA t h)).fderiv_right (by decide : (1:WithTop ℕ∞)+1≤2)).continuousAt.comp_continuousWithinAt cA
    have h₂ := (field_contDiff_one τ X).continuous.continuousAt.comp_continuousWithinAt ((rc t h).prodMk cA)
    exact h₁.clm_apply h₂
  have cV : ContinuousOn V (Icc 0 T) := continuousOn_const.mul
    ((continuous_leg P (fun t h => (hp t h).1) odeP).add (continuous_leg M (fun t h => (hm t h).1) odeM))
  have boundV (t) (t' : t∈Icc 0 T) : ‖V t‖≤(2*C*|ε| *h)*‖r t‖ := by
    have step (A : ℝ→Param) (good : ∀ s∈Icc 0 T, A s∈S ∧ ‖A s-A 0‖≤h) :
        |D (r t) (A t)-D (r t) (A 0)|≤C*‖r t‖*h :=
      (bound (r t) _ (good t t').1 _ (good 0 h0).1).trans
        (mul_le_mul_of_nonneg_left (good t t').2 (mul_nonneg hC (norm_nonneg _)))
    have rev : D (r t) (M 0)= -D (r t) (P 0) := by
      rw [start];apply direction_parity _ _ _ _ even
      rw [←start];exact (hk _ (hm 0 h0).1).differentiableAt (by decide)
    have eq : V t=ε*((D (r t) (P t)-D (r t) (P 0))+(D (r t) (M t)-D (r t) (M 0))) := by
      dsimp only [V];rw [rev];ring
    rw [eq,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (step P hp) (step M hm))) (abs_nonneg _)).trans_eq (by ring)
  exact MirrorParity.displacement_from_clock ht rc cV od boundV

private theorem norm_le_length {m : ℕ} (z : State m) (j : Fin m) :
    ‖ReLUBulk.neuron z j‖≤CircleTangentDrift.length z j := by
  change max |z (j,0)| (max |z (j,1)| |z (j,2)|) ≤ _
  apply max_le (CircleTangentDrift.readout_bound _ _)
  apply max_le
  · simpa only [pre,one_mul,zero_mul,add_zero] using CircleTangentDrift.pre_bound z j (1,0) (by norm_num [CircleTangentDrift.UnitInput])
  · simpa only [pre,one_mul,zero_mul,zero_add] using CircleTangentDrift.pre_bound z j (0,1) (by norm_num [CircleTangentDrift.UnitInput])

/-- Uniform compact-chamber bound for *actual* one-turn tangent atoms.
The same finite constant works for all training sign patterns and widths. The
two annular path claims are stated separately for direct use after localization. -/
theorem off_face_radial {N : ℕ} (x : Fin N→Plane) (u : Fin N) (τ B d : ℝ) (hd : 0<d) :
    ∃ C : ℝ, 0≤C ∧ ∀ {m : ℕ} {y : Fin N→ℝ} {ε T ρ : ℝ} {z : ℝ→State m},
    IsFlow x y ε τ T z → 0≤T → ∀ j k : Fin m,
    (∀ i, CircleTangentDrift.UnitInput (x i)) →
    (∀ t∈Icc 0 T, CircleTangentDrift.Tube ρ (z 0) (z t)) →
    (∀ i, ρ*CircleTangentDrift.length (z 0) j < |pre (z 0) j (x i)|) →
    ReLUBulk.neuron (z 0) k=reflect (ReLUBulk.neuron (z 0) j) →
    (∀ t∈Icc 0 T, ReLUBulk.neuron (z t) j∈annulus B d ∧ ReLUBulk.neuron (z t) k∈annulus B d) →
    ∀ (g : Fin m→ℝ), (∀ l, Admissible (pre (z T) l (x u)) (g l)) →
    let g₀ := fun l => CircleTangentDrift.actualGate (pre (z 0) l (x u))
    let f := fun p (a : Fin m→ℝ) l => radialAtom τ (x u) (a l) (ReLUBulk.neuron p l)
    |(f (z T) g j+f (z T) g k)-(f (z 0) g₀ j+f (z 0) g₀ k)| ≤
      C*|ε| *ρ*CircleTangentDrift.length (z 0) j*residualArea (fun t => residual x y ε (z t)) T := by
  let S := annulus B d
  let gate := fun (b : Fin N→Bool) i => if b i then (1:ℝ) else 0
  let X := fun b i => frozenSite (gate b i) (x i)
  let K := fun b => radialChart τ (x u) (gate b u)
  have jet (b) (p) (hp : p∈S) : ContDiffAt ℝ 2 (K b) p := radialChart_smooth _ _ _ (hd.trans_le hp.2)
  choose C C' using fun b => compact_direction (K b) S (annulus_compact B d) (jet b) τ (X b)
  refine ⟨2*∑ b, (C b:ℝ),by positivity,?_⟩
  intro m y ε T ρ z F ht j k hx tube out hi reg g ad g₀ f
  let b : Fin N→Bool := fun i => decide (0<pre (z 0) j (x i))
  have acts (i) : gate b i=CircleTangentDrift.actualGate (pre (z 0) j (x i)) := by simp [gate,b,CircleTangentDrift.actualGate]
  have xeq : X b=ReLUBulk.chart x (z 0) j := funext fun i => by simp only [X,ReLUBulk.chart,acts]
  obtain ⟨ce,len,pres⟩ := ReLUBulk.mirror_chart x hi
  have out' (i) : ρ*CircleTangentDrift.length (z 0) k < |pre (z 0) k (x i)| := by rw [len,pres];exact out i
  obtain ⟨P,eP,dP⟩ := ReLUBulk.physical_chart F ht j hx tube out
  obtain ⟨M,eM,dM⟩ := ReLUBulk.physical_chart F ht k hx tube out'
  rw [←xeq] at dP
  rw [ce,←xeq] at dM
  have h0 : (0:ℝ)∈Icc 0 T := ⟨le_rfl,ht⟩
  have hT : T∈Icc 0 T := ⟨ht,le_rfl⟩
  have move (l) (t) (h : t∈Icc 0 T) :
      ‖ReLUBulk.neuron (z t) l-ReLUBulk.neuron (z 0) l‖≤ρ*CircleTangentDrift.length (z 0) l :=
    (norm_le_length (z t-z 0) l).trans (tube t h l)
  have B' := compact_pair (K b) S (jet b) (radialChart_reflect _ _ _) τ (X b) ht (C b).coe_nonneg (C' b)
    (fun t => residual x y ε (z t))
    (continuousOn_pi.mpr fun i => by simpa only [uIcc_of_le ht] using (residual_ac F i).continuousOn)
    P M dP dM (by rw [eP h0,eM h0];exact hi)
    (fun t h => by rw [eP h,eP h0];exact ⟨(reg t h).1,move j t h⟩)
    (fun t h => by rw [eM h,eM h0,←len];exact ⟨(reg t h).2,move k t h⟩)
  rw [eP hT,eM hT,eP h0,eM h0] at B'
  have mks (l) (p : State m) (a : Fin m→ℝ) (ha : Admissible (pre p l (x u)) (a l)) (eq : a l=gate b u) :
      f p a l=K b (ReLUBulk.neuron p l) := (chart_eq τ (x u) (a l) (ReLUBulk.neuron p l) ha).trans (by rw [eq])
  have ej := ReLUFacePrimitive.off_gate (hx u) (tube T hT) (out u) (ad j)
  have ek := ReLUFacePrimitive.off_gate (hx u) (tube T hT) (out' u) (ad k)
  rw [pres] at ek
  have gj : g₀ j=gate b u := (acts _).symm
  have gk : g₀ k=gate b u := by dsimp only [g₀];rw [pres,acts]
  rw [mks j _ g (ad j) (ej.trans gj),mks k _ g (ad k) (ek.trans gj),
    mks j _ g₀ (CircleTangentDrift.actualGate_admissible _) gj,mks k _ g₀ (CircleTangentDrift.actualGate_admissible _) gk]
  apply B'.trans
  have bC := Finset.single_le_sum (s:=Finset.univ) (f:=fun b => (C b:ℝ)) (fun i _ => (C i).coe_nonneg) (Finset.mem_univ b)
  have non : 0≤ρ*CircleTangentDrift.length (z 0) j := (norm_nonneg _).trans (move j 0 h0)
  have step := mul_le_mul_of_nonneg_right bC (mul_nonneg (mul_nonneg (abs_nonneg ε) non)
    (residualArea_nonneg (fun t => residual x y ε (z t)) ht))
  linarith only [show 0≤2*((∑ b, (C b:ℝ))*(|ε| *(ρ*CircleTangentDrift.length (z 0) j)*residualArea (fun t => residual x y ε (z t)) T)-
    C b*(|ε| *(ρ*CircleTangentDrift.length (z 0) j)*residualArea (fun t => residual x y ε (z t)) T)) from mul_nonneg (by norm_num) (sub_nonneg.mpr step)]

end CircleFiniteWidth.ReLURadialBulk
