module
public import ReLUFixedMark
public import ReLUHeadlineMarks
import all ReLUMixedCanonical
import all ReLUHeadlinePrefix
import all KappaPathTrace
import Mathlib.Tactic

/-! Transport between the physical amplitude parametrization and the
released constant/mixed mesh, preserving both positions and measured flux. -/
@[expose] public section
noncomputable section
open Real CircleFiniteMesh CircleKappaLargeGrid
namespace CircleFiniteWidth.ReLUObservedTransfer
open ReLUGaussianFlux ReLUHeadlinePrefix ReLUFixedMark

def transport {N a b c C c' C' : ℝ} (hc : c=c') (hC : C=C') (f : PathFamily N a b c C) :
    PathFamily N a b c' C' := hc ▸ hC ▸ f

private theorem prefix_transport {N a b c C c' C' : ℝ} (hc : c=c') (hC : C=C') (f : PathFamily N a b c C) (T : ℝ) :
    prefixLabel (transport hc hC f) T=prefixLabel f T := by subst c' C';rfl

private theorem xm_transport {N a b c C c' C' : ℝ} (hc : c=c') (hC : C=C') (f : PathFamily N a b c C) :
    (transport hc hC f).xm=f.xm := by subst c' C';rfl

theorem mask_eq (mixed : Bool) (x : ℝ) : mask mixed x=amplitude mixed*x := by
  cases mixed <;> simp [mask,amplitude]

def asFace {N : ℕ} {mixed q : Bool} (f : Mesh N mixed (SmoothBias.rate q)) (i : Fin N) (d : Bool) :
    Face (amplitude mixed) q i d := transport (mask_eq mixed _) (mask_eq mixed _) (f i d)

theorem prefix_asFace {N : ℕ} {mixed q : Bool} (f : Mesh N mixed (SmoothBias.rate q)) (i : Fin N) (d : Bool) (T : ℝ) :
    prefixLabel (asFace f i d) T=prefixLabel (f i d) T := prefix_transport _ _ _ _

theorem immediateSelected {N : ℕ} (hn : 3≤N) (ho : Odd N) (mixed q : Bool)
    (rt : SmoothBias.rate q=1/2 ∨ SmoothBias.rate q=2) (i : Fin N) (d : Bool) :
    N=3 → mixed=true → q=false → speed N i d=0 →
    ∀ t,ReLUResonance.zeroTime (rate0 N (SmoothBias.rate q)) (rate1 N (SmoothBias.rate q))<t →
      ∀ z,(asFace (mesh hn ho mixed rt) i d).xm z t≠0 := by
  intro three mix slow zero
  subst mixed q
  unfold asFace
  rw [xm_transport]
  exact ReLUMixedCanonical.canonical_selected hn ho rt i d three (by norm_num [SmoothBias.rate]) zero

end CircleFiniteWidth.ReLUObservedTransfer
