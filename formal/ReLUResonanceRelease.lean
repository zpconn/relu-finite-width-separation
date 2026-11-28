module
public import ReLUSectorCount
public import ReLUFacePhysical
import all ReLUFacePrimitive
import all ReLUFacePhysical
import all CircleEscape
import all MirrorParity
import all StrataDynamics
import all CircleFlowPath
import all CircleTangentDrift
import Mathlib.Tactic

/-! On the two mirrored resonant faces the two exact one-sided normal
velocities use the same instantaneous readout multiplier. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real CircleFlowPath CircleTangentDrift
open CircleReLUFaceStability CircleFiniteWidth.ReLUFacePrimitive CircleFiniteWidth.ReLUSectorCount
namespace CircleFiniteWidth.ReLUResonanceRelease

def Resonant (i l : Fin 3) := (i=1 ∧ l=2) ∨ (i=2 ∧ l=1)

theorem ambient_resonant {i l : Fin 3} (hl : Resonant i l) {g : Fin 3 → ℝ}
    (h0 : g 0=0) (h1 : g l=1) (r : Fin 3 → ℝ) :
    ambient (circleInput 3) i g r = r l/6 := by
  have coords : circleInput 3 0=(1,0) ∧ circleInput 3 1=(-1/2,sqrt 3/2) ∧
      circleInput 3 2=(-1/2,-sqrt 3/2) := grid_coords
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [ambient,show (Finset.univ.erase (1:Fin 3)) = {0,2} by decide]
    simp [h0,h1,coords.2.1,coords.2.2,CircleStrataDynamics.dot]
    have sq3 := sq_sqrt (by norm_num : (0:ℝ)≤3)
    linear_combination r 2 / 12 * sq3
  · rw [ambient,show (Finset.univ.erase (2:Fin 3)) = {0,1} by decide]
    simp [h0,h1,coords.2.1,coords.2.2,CircleStrataDynamics.dot]
    have sq3 := sq_sqrt (by norm_num : (0:ℝ)≤3)
    linear_combination r 1 / 12 * sq3

theorem own_dot (i : Fin 3) : CircleStrataDynamics.dot (circleInput 3 i) (circleInput 3 i)=1 := by
  change cos _*cos _ + sin _*sin _=1
  simpa only [←sq] using cos_sq_add_sin_sq (2*π/(3:ℕ)*(i.val:ℝ))

theorem physical_resonant {m : ℕ} {y : Fin 3 → ℝ} {ε τ T ρ : ℝ}
    (he : 0<ε) (hτ : 0<τ) (hT : 0≤T) {z : ℝ → State m} (i l : Fin 3) (j : Fin m)
    (F : IsFlow (circleInput 3) y ε τ T z) (ha : z 0 (j,0)≠0) (hl : Resonant i l)
    (tube : ∀ t∈uIcc 0 T,Tube ρ (z 0) (z t))
    (outside : ∀ k,k≠i → ρ*length (z 0) j < |pre (z 0) j (circleInput 3 k)|)
    (h0 : actualGate (pre (z 0) j (circleInput 3 0))=0)
    (h1 : actualGate (pre (z 0) j (circleInput 3 l))=1) :
    let c := fun t => z t (j,0)/(6*|z 0 (j,0)|)
    let r := fun t => residual (circleInput 3) y ε (z t)
    Window (fun t => c t*r t l) (fun t => -(c t*(2*r t i-r t l)))
      (normalCoord ε τ z j (circleInput 3 i)) 0 T 0 := by
  intro c r
  have w := exact_physical_window he hτ hT i j F ha (own_dot i) grid_unit tube outside
  simp_rw [ambient_resonant (g:=fun k => actualGate (pre (z 0) j (circleInput 3 k))) hl h0 h1] at w
  convert w using 1 <;> funext t <;> dsimp [c,r] <;> ring

theorem multiplier_sign {m : ℕ} {z : ℝ → State m} {ρ T : ℝ} {j : Fin m}
    (ha : z 0 (j,0)≠0) (tube : ∀ t∈Icc 0 T, Tube ρ (z 0) (z t))
    (small : ρ*length (z 0) j < |z 0 (j,0)|) :
    (∀ t∈Icc 0 T, 0<z t (j,0)/(6*|z 0 (j,0)|)) ∨
    (∀ t∈Icc 0 T, z t (j,0)/(6*|z 0 (j,0)|)<0) := by
  have close (t) (ht : t∈Icc 0 T) := (readout_bound (z t-z 0) j).trans_lt ((tube t ht j).trans_lt small)
  have den : 0<6*|z 0 (j,0)| := mul_pos (by norm_num) (abs_pos.mpr ha)
  rcases lt_or_gt_of_ne ha with hneg|hpos
  · right;intro t ht;apply div_neg_of_neg_of_pos _ den
    have h := close t ht
    change |z t (j,0)-z 0 (j,0)| < |z 0 (j,0)| at h
    rw [abs_of_neg hneg,abs_lt] at h;linarith [h.2]
  · left;intro t ht;apply div_pos _ den
    have h := close t ht
    change |z t (j,0)-z 0 (j,0)| < |z 0 (j,0)| at h
    rw [abs_of_pos hpos,abs_lt] at h;linarith [h.1]

end CircleFiniteWidth.ReLUResonanceRelease
