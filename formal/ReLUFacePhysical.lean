module
public import ReLUFaceWindows
public import ReLUFacePrimitive
import all ReLUFacePrimitive
import all CircleFlowPath
import Mathlib.Tactic

/-! The exact and reference one-dimensional windows obtained directly from an
actual finite-network trajectory on a one-face tube. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory CircleFlowPath CircleKink CircleTangentDrift
open CircleFiniteWidth.ReLUFacePrimitive
namespace CircleReLUFaceStability

abbrev normalCoord {m : ℕ} (ε τ : ℝ) (z : ℝ → State m) (j : Fin m) (v : ℝ × ℝ) (t : ℝ) :=
  pre (z t) j v/(ε*τ*|z 0 (j,0)|)

private theorem normal_ac {m N : ℕ} {x : Fin N → ℝ × ℝ} {y : Fin N → ℝ} {ε τ T : ℝ}
    {z : ℝ → State m} (F : IsFlow x y ε τ T z) (j : Fin m) (v : ℝ × ℝ) :
    AbsolutelyContinuousOnInterval (normalCoord ε τ z j v) 0 T := by
  change AbsolutelyContinuousOnInterval (fun t => pre (z t) j v/(ε*τ*|z 0 (j,0)|)) 0 T
  simpa only [pre,div_eq_inv_mul] using (((F.ac (j,1)).const_mul v.1).fun_add
    ((F.ac (j,2)).const_mul v.2)).const_mul (ε*τ*|z 0 (j,0)|)⁻¹

private theorem affine_gate (A u s g : ℝ) : normalVelocity (A*u) (A*(u+s)) g=A*(u+s*g) := by
  unfold normalVelocity;ring

/-- For resonance the signed movement between the physical roots can be much smaller
than a norm error estimate. This exact inclusion retains the moving readout and residual. -/
theorem exact_physical_window {m N : ℕ} {x : Fin N → ℝ × ℝ} {y : Fin N → ℝ}
    {ε τ T ρ : ℝ} (he : 0<ε) (hτ : 0<τ) (ht : 0 ≤ T) {z : ℝ → State m} (i : Fin N) (j : Fin m)
    (F : IsFlow x y ε τ T z) (ha : z 0 (j,0)≠0) (hi : CircleStrataDynamics.dot (x i) (x i)=1)
    (hx : ∀ l,UnitInput (x l)) (tube : ∀ t∈uIcc 0 T,Tube ρ (z 0) (z t))
    (outside : ∀ l,l≠i → ρ*length (z 0) j < |pre (z 0) j (x l)|) :
    let a := fun t => z t (j,0)/|z 0 (j,0)|
    let r := fun t => residual x y ε (z t)
    let g₀ := fun l => actualGate (pre (z 0) j (x l))
    let u := fun t => ambient x i g₀ (r t)
    Window (fun t => a t*u t) (fun t => a t*(u t+(-r t i/N))) (normalCoord ε τ z j (x i)) 0 T 0 := by
  intro a r g₀ u
  refine ⟨normal_ac F j (x i),?_⟩
  filter_upwards [ae_restrict_of_ae F.compatible,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hc hm
  have ht' : t∈uIcc 0 T := by rw [uIcc_of_le ht];exact ⟨hm.1.le,hm.2⟩
  obtain ⟨g,ag,v⟩ := hc ht'
  have dh := scaled_normal_derivative x i j he hτ ha z (r t) g v
  have off := fun l hl => off_gate (hx l) (tube t ht') (outside l hl) (ag l j)
  refine ⟨g i j,_,rescaled_gate (by positivity) (ag i j),dh,?_⟩
  rw [affine_gate,split_drive _ _ _ g₀ _ hi off]
  simp [a,u]

/-- The reference window uses a fixed initial readout sign and the two population
residual modes. Its perturbation is controlled directly by the physical tube and
the observed finite-versus-reference residual discrepancy. -/
theorem approximate_physical_window {m N : ℕ} {x : Fin N → ℝ × ℝ} {y : Fin N → ℝ}
    {ε τ T ρ E : ℝ} (he : 0<ε) (hτ : 0<τ) (ht : 0 ≤ T) {z : ℝ → State m} (i : Fin N) (j : Fin m)
    (F : IsFlow x y ε τ T z) (ha : z 0 (j,0)≠0) (hi : CircleStrataDynamics.dot (x i) (x i)=1)
    (hx : ∀ l,UnitInput (x l)) (hd : ∀ l, |CircleStrataDynamics.dot (x l) (x i)| ≤ 1)
    (tube : ∀ t∈uIcc 0 T,Tube ρ (z 0) (z t))
    (outside : ∀ l,l≠i → ρ*length (z 0) j < |pre (z 0) j (x l)|) (r₀ : ℝ → Fin N → ℝ)
    (err : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ((ρ*length (z 0) j)/|z 0 (j,0)|)*‖residual x y ε (z t)‖+
      ‖residual x y ε (z t)-r₀ t‖ ≤ E) :
    let a := z 0 (j,0)/|z 0 (j,0)|
    let g₀ := fun l => actualGate (pre (z 0) j (x l))
    let u := fun t => ambient x i g₀ (r₀ t)
    Window (fun t => a*u t) (fun t => a*(u t+(-r₀ t i/N))) (normalCoord ε τ z j (x i)) 0 T E := by
  intro a g₀ u
  refine ⟨normal_ac F j (x i),?_⟩
  have step := physical_face_ode he hτ i j F ha hi hx hd tube outside r₀
  filter_upwards [ae_restrict_of_ae step,err,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t h he' hm
  have ht' : t∈uIcc 0 T := by rw [uIcc_of_le ht];exact ⟨hm.1.le,hm.2⟩
  obtain ⟨g,e,hg,hv,hb⟩ := h ht'
  refine ⟨g,_,hg,hv,?_⟩
  rw [affine_gate]
  simpa only [a,u,g₀,add_sub_cancel_left] using hb.trans he'

end CircleReLUFaceStability
