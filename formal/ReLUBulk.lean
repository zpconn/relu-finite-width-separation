module
public import ReLUFacePrimitive
public import SmoothJetBounds
public import MirrorDrift
public import SmoothReadout
import all MirrorParity
import all CircleFlowPath
import all CircleTangentDrift
import all StrataDynamics
import Mathlib.Tactic

/-! An actual moving ReLU neuron outside the training tubes solves the smooth
bilinear equations of its initial sign pattern, driven by the residual of the
whole network. The off-face pair increment thus admits a quadratic estimate. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter CircleFlowPath MirrorParity
namespace CircleFiniteWidth.ReLUBulk

abbrev neuron {m : ℕ} (z : State m) (j : Fin m) : Param := (z (j,0),z (j,1),z (j,2))
def chart {N m : ℕ} (x : Fin N → Plane) (z : State m) (j : Fin m) (i : Fin N) : Site :=
  frozenSite (CircleTangentDrift.actualGate (pre z j (x i))) (x i)

theorem physical_velocity {m N : ℕ} (τ ε : ℝ) (x : Fin N → Plane) (p : State m)
    (j : Fin m) (r : Fin N → ℝ) (g : Fin N → Fin m → ℝ)
    (hg : ∀ i, Admissible (pre p j (x i)) (g i j)) :
    neuron (velocity τ (fun i => row ε p (x i) (g i)) r) j =
      ε • field τ r (fun i => frozenSite (g i j) (x i)) (neuron p j) := by
  have h₁ := CircleStrataDynamics.velocity_hidden τ ε x p g r j (1,0)
  have h₂ := CircleStrataDynamics.velocity_hidden τ ε x p g r j (0,1)
  simp only [CircleStrataDynamics.dot,CircleStrataDynamics.hidden,mul_one,mul_zero,add_zero,zero_add] at h₁ h₂
  have h₀ := CircleStrataDynamics.velocity_readout τ ε x p g r j
  have hs (i : Fin N) : val (frozenSite (g i j) (x i)) (neuron p j).2=max (pre p j (x i)) 0 :=
    gate_times_input (hg i)
  apply Prod.ext
  · change _ = ε*(-(1/(N:ℝ))*∑ i, r i*val (frozenSite (g i j) (x i)) (neuron p j).2)
    simp_rw [hs]
    rw [h₀];ring
  · apply Prod.ext
    · change velocity τ (fun i => row ε p (x i) (g i)) r (j,1) = ε*(-(τ/(N:ℝ))*p (j,0)*∑ i, r i*slope (frozenSite (g i j) (x i)) (neuron p j).2*(x i).1)
      rw [h₁];simp only [frozen_slope,mul_assoc];ring
    · change velocity τ (fun i => row ε p (x i) (g i)) r (j,2) = ε*(-(τ/(N:ℝ))*p (j,0)*∑ i, r i*slope (frozenSite (g i j) (x i)) (neuron p j).2*(x i).2)
      rw [h₂];simp only [frozen_slope,mul_assoc];ring

private theorem scalar_extension {p V : ℝ→ℝ} {T : ℝ} (ht : 0≤T)
    (ac : AbsolutelyContinuousOnInterval p 0 T) (hc : ContinuousOn V (Icc 0 T))
    (ode : ∀ᵐ t, t∈Icc 0 T → HasDerivAt p (V t) t) :
    ∃ P : ℝ→ℝ, EqOn P p (Icc 0 T) ∧ ∀ t∈Icc 0 T, HasDerivAt P (V t) t := by
  let W := IccExtend ht (fun s : Icc 0 T => V s.val)
  have cW : Continuous W := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hc)
  have eqW (t : ℝ) (h : t∈Icc 0 T) : W t=V t := IccExtend_of_mem _ _ h
  refine ⟨fun t => p 0 + ∫ s in (0:ℝ)..t, W s,?_,?_⟩
  · intro t h
    have sub : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le h.1,uIcc_of_le ht];exact Icc_subset_Icc le_rfl h.2
    have integral := (ac.mono sub).integral_deriv_eq_sub
    have eq : (∫ s in (0:ℝ)..t, W s) = ∫ s in (0:ℝ)..t, deriv p s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ode] with s hs hm
      have mem : s∈Icc 0 T := by rw [←uIcc_of_le ht];exact sub (uIoc_subset_uIcc hm)
      exact (eqW _ mem).trans (hs mem).deriv.symm
    change p 0 + (∫ s in (0:ℝ)..t, W s) = p t
    rw [eq,integral];ring
  · intro t h
    rw [←eqW _ h]
    exact (intervalIntegral.integral_hasDerivAt_right (cW.intervalIntegrable _ _)
      cW.aestronglyMeasurable.stronglyMeasurableAtFilter cW.continuousAt).const_add _

/-- Smooth chart realization with the same physical values including both endpoints.
The closed-interval derivative is furnished by extending the actual smooth velocity. -/
theorem physical_chart {m N : ℕ} {x : Fin N → Plane} {y : Fin N→ℝ} {ε τ T ρ : ℝ}
    {z : ℝ→State m} (F : IsFlow x y ε τ T z) (ht : 0≤T) (j : Fin m)
    (hx : ∀ i, CircleTangentDrift.UnitInput (x i))
    (tube : ∀ t∈Icc 0 T, CircleTangentDrift.Tube ρ (z 0) (z t))
    (out : ∀ i, ρ*CircleTangentDrift.length (z 0) j < |pre (z 0) j (x i)|) :
    ∃ P : ℝ→Param, EqOn P (fun t => neuron (z t) j) (Icc 0 T) ∧
      ∀ t∈Icc 0 T, HasDerivAt P (ε • field τ (residual x y ε (z t)) (chart x (z 0) j) (P t)) t := by
  let r := fun t => residual x y ε (z t)
  let p := fun t => neuron (z t) j
  let V := fun t => ε • field τ (r t) (chart x (z 0) j) (p t)
  have rc : ContinuousOn r (Icc 0 T) := continuousOn_pi.mpr fun i => by simpa only [uIcc_of_le ht] using (residual_ac F i).continuousOn
  have pc' (k : Fin 3) : ContinuousOn (fun t => z t (j,k)) (Icc 0 T) := by simpa only [uIcc_of_le ht] using (F.ac (j,k)).continuousOn
  have pc : ContinuousOn p (Icc 0 T) := (pc' 0).prodMk ((pc' 1).prodMk (pc' 2))
  have vc : ContinuousOn V (Icc 0 T) := (continuousOn_const (c:=ε)).smul ((field_contDiff_one τ (chart x (z 0) j)).continuous.comp_continuousOn (rc.prodMk pc))
  have ode : ∀ᵐ t, t∈Icc 0 T → HasDerivAt p (V t) t := by
    filter_upwards [F.compatible] with t ok hm
    obtain ⟨g,ag,hg⟩ := ok (uIcc_of_le ht ▸ hm : t∈uIcc 0 T)
    have gate (i) := ReLUFacePrimitive.off_gate (hx i) (tube t hm) (out i) (ag i j)
    have vel := physical_velocity τ ε x (z t) j (r t) g (fun i => ag i j)
    simp_rw [gate] at vel
    exact ((hg (j,0)).prodMk ((hg (j,1)).prodMk (hg (j,2)))).congr_deriv vel
  obtain ⟨a,ea,da⟩ := scalar_extension ht (F.ac (j,0)) vc.fst (ode.mono fun _ h hm => (h hm).fst)
  obtain ⟨b,eb,db⟩ := scalar_extension ht (F.ac (j,1)) vc.snd.fst (ode.mono fun _ h hm => (h hm).snd.fst)
  obtain ⟨c,ec,dc⟩ := scalar_extension ht (F.ac (j,2)) vc.snd.snd (ode.mono fun _ h hm => (h hm).snd.snd)
  let P := fun t => (a t,b t,c t)
  have eq : EqOn P p (Icc 0 T) := fun t hm => Prod.ext (ea hm) (Prod.ext (eb hm) (ec hm))
  refine ⟨P,eq,fun t hm => ?_⟩
  rw [eq hm]
  exact (da t hm).prodMk ((db t hm).prodMk (dc t hm))

/-- The actual tangent entry of a single neuron on a fixed-gate chamber is the
smooth bilinear-site atom, including the same two trainable layers. -/
theorem atom_in_chart {N m : ℕ} (x : Fin N → Plane) {p₀ p : State m} (τ : ℝ) (j : Fin m)
    (g : Fin N → Fin m → ℝ) (ad : ∀ i, Admissible (pre p j (x i)) (g i j))
    (fixed : ∀ i, g i j=CircleTangentDrift.actualGate (pre p₀ j (x i))) (u v : Fin N) :
    CircleTangentDrift.atom τ p p (x u) (x v) (g u) (g v) j =
      kernel τ (chart x p₀ j u) (chart x p₀ j v) (neuron p j) := by
  have val' (i : Fin N) : val (chart x p₀ j i) (neuron p j).2=max (pre p j (x i)) 0 := by
    change CircleTangentDrift.actualGate (pre p₀ j (x i))*pre p j (x i)=_
    rw [←fixed];exact gate_times_input (ad i)
  unfold kernel
  rw [val',val']
  simp only [chart,frozen_slope,←fixed]
  unfold CircleTangentDrift.atom CircleTangentDrift.dot dot
  dsimp [frozenSite]
  ring

theorem mirror_chart {N m : ℕ} (x : Fin N → Plane) {p : State m} {j k : Fin m}
    (hi : neuron p k=reflect (neuron p j)) :
    chart x p k=chart x p j ∧ CircleTangentDrift.length p k=CircleTangentDrift.length p j ∧
      ∀ i, pre p k (x i)=pre p j (x i) := by
  have ha : p (k,0)= -p (j,0) := congrArg Prod.fst hi
  have hb : p (k,1)=p (j,1) := congrArg (fun q => q.2.1) hi
  have hc : p (k,2)=p (j,2) := congrArg (fun q => q.2.2) hi
  have eq (i) : pre p k (x i)=pre p j (x i) := by simp only [pre,hb,hc]
  refine ⟨funext fun i => by rw [chart,chart,eq],?_,eq⟩
  simp [CircleTangentDrift.length,Fin.sum_univ_three,ha,hb,hc]

/-- Uniform physical grid-atom estimate. The inverse-root-width parameter ε may
be set to 1/√(2L); the residual area is measured on the same physical flow.
The hypotheses on the exceptional complement are just localization and exclusion
of training-face tubes at the initial neuron. -/
theorem off_face_grid (N : ℕ) (τ : ℝ) :
    ∃ A C : ℝ, 0≤A ∧ 0≤C ∧ ∀ {m : ℕ} {x : Fin N → Plane} {y : Fin N→ℝ} {ε T ρ : ℝ}
      {z : ℝ→State m} (_F : IsFlow x y ε τ T z) (_ht : 0≤T) (j k : Fin m)
      (_hx : ∀ i, CircleTangentDrift.UnitInput (x i))
      (_tube : ∀ t∈Icc 0 T, CircleTangentDrift.Tube ρ (z 0) (z t))
      (_out : ∀ i, ρ*CircleTangentDrift.length (z 0) j < |pre (z 0) j (x i)|)
      (_hi : neuron (z 0) k=reflect (neuron (z 0) j))
      (_small : |ε| *A*residualArea (fun t => residual x y ε (z t)) T≤1/2)
      (g : Fin N → Fin m → ℝ) (_ad : ∀ i l, Admissible (pre (z T) l (x i)) (g i l)) (u v : Fin N),
      let g₀ := fun i l => CircleTangentDrift.actualGate (pre (z 0) l (x i))
      let atom := fun p (h : Fin N→Fin m→ℝ) l => CircleTangentDrift.atom τ p p (x u) (x v) (h u) (h v) l
      |(atom (z T) g j + atom (z T) g k) - (atom (z 0) g₀ j + atom (z 0) g₀ k)| ≤
        C*(1+‖neuron (z 0) j‖)^4 * ε^2 * (residualArea (fun t => residual x y ε (z t)) T)^2 := by
  obtain ⟨A,B,K,hA,hB,_,jets⟩ := CircleSmoothJets.uniform_site_bounds N τ 1 le_rfl
  refine ⟨A,108*A*B,hA,by positivity,?_⟩
  intro m x y ε T ρ z F ht j k hx tube out hi small g ad u v g₀ atom
  let X := chart x (z 0) j
  have Xb (i) : CircleSmoothJets.SiteBounds 1 (X i) := by
    apply CircleSmoothJets.frozen_bounds le_rfl
    · have h := CircleTangentDrift.actualGate_admissible (pre (z 0) j (x i))
      exact (abs_of_nonneg h.1).trans_le h.2.1
    all_goals have b := hx i;unfold CircleTangentDrift.UnitInput at b
    · exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs];nlinarith [sq_nonneg (x i).2])
    · exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs];nlinarith [sq_nonneg (x i).1])
  obtain ⟨charts,len,pres⟩ := mirror_chart x hi
  have out' (i) : ρ*CircleTangentDrift.length (z 0) k < |pre (z 0) k (x i)| := by rw [len,pres];exact out i
  obtain ⟨P,eP,dP⟩ := physical_chart F ht j hx tube out
  obtain ⟨M,eM,dM⟩ := physical_chart F ht k hx tube out'
  rw [charts] at dM
  have m₀ : (0:ℝ)∈Icc 0 T := ⟨le_rfl,ht⟩
  have mT : T∈Icc 0 T := ⟨ht,le_rfl⟩
  have c := mirrored_residual_area_bound X (X u) (X v) (fun t => residual x y ε (z t)) P M ht hA hB
    (continuousOn_pi.mpr fun i => by simpa only [uIcc_of_le ht] using (residual_ac F i).continuousOn)
    (by rw [eP m₀,eM m₀];exact hi) dP dM
    (fun r p => (jets (X u) (X v) X (Xb u) (Xb v) Xb r p p).1)
    (fun r p q => (jets (X u) (X v) X (Xb u) (Xb v) Xb r p q).2.1) small
  rw [eP mT,eM mT,eP m₀,eM m₀] at c
  have aj := atom_in_chart x τ j g (fun i => ad i j)
    (fun i => ReLUFacePrimitive.off_gate (hx i) (tube T mT) (out i) (ad i j)) u v
  have ak := atom_in_chart x τ k g (fun i => ad i k)
    (fun i => ReLUFacePrimitive.off_gate (hx i) (tube T mT) (out' i) (ad i k)) u v
  have z₀ (l : Fin m) := atom_in_chart (p₀:=z 0) (p:=z 0) x τ l g₀
    (fun i => CircleTangentDrift.actualGate_admissible _) (fun _ => rfl) u v
  dsimp only [atom]
  rw [aj,ak,z₀ j,z₀ k,charts]
  exact c

end CircleFiniteWidth.ReLUBulk
