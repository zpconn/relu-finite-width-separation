module
public import SmoothStaticAtom
public import SmoothJetBounds
public import SmoothDuhamel
import all MirrorParity
import Mathlib.Tactic

/-! Common input and observable for the mirrored smooth and fixed-mask
network, with residual sign f-y and m=2L. -/
@[expose] public section
noncomputable section
open Real Set MirrorParity CircleTangentDrift CircleSmoothDuhamel CircleSmoothJets
open CircleFiniteWidth.SmoothStaticAtom CircleFiniteWidth.SmoothKernelMotion
namespace CircleFiniteWidth.SmoothGoodDynamics

def training {N L : ℕ} (M : Model) (z : Fin L → Param) (j : Fin L) (i : Fin N) :=
  M.site (z j) (circleGrid N i)

def query {L : ℕ} (M : Model) (z : Fin L → Param) (a : ℝ) (j : Fin L) :=
  M.site (z j) (anglePoint a)

def rawR {N L : ℕ} (M : Model) (z : Fin L → Param) (y : Fin N → ℝ)
    (P Q : Fin L → ℝ → Param) (t : ℝ) :=
  MirrorParity.residual (kick L) (training M z) y (fun j => P j t) (fun j => Q j t)

def gridGram {N L : ℕ} (M : Model) (τ : ℝ) (z : Fin L → Param) (P Q : Fin L → ℝ → Param)
    (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i k => empirical ((kick L)^2) τ (fun j => training M z j i) (fun j => training M z j k) P Q t

def meanRow {N L : ℕ} (M : Model) (τ : ℝ) (z : Fin L → Param) (P Q : Fin L → ℝ → Param)
    (t : ℝ) : Fin N → ℝ :=
  fun i => circleRow ((kick L)^2) τ (query M z) (fun j => training M z j i) P Q t

def readout {L : ℕ} (M : Model) (z : Fin L → Param) (P Q : Fin L → ℝ → Param) :=
  angularOutput (kick L) (query M z) P Q

def endpoint {L : ℕ} (M : Model) (z : Fin L → Param) (P Q : Fin L → ℝ → Param) :=
  terminal (readout M z P Q)

/-- Physical gradient flow from the mirrored pair seeds. -/
structure Paths {N L : ℕ} (M : Model) (τ : ℝ) (z : Fin L → Param) (y : Fin N → ℝ)
    (P Q : Fin L → ℝ → Param) : Prop where
  positive_init : ∀ j, P j 0=z j
  negative_init : ∀ j, Q j 0=reflect (z j)
  positive_ode : ∀ j t, 0≤t → HasDerivAt (P j)
    (kick L • field τ (rawR M z y P Q t) (training M z j) (P j t)) t
  negative_ode : ∀ j t, 0≤t → HasDerivAt (Q j)
    (kick L • field τ (rawR M z y P Q t) (training M z j) (Q j t)) t

/-- Uniform C³ assumptions at every direction of norm at most one. -/
def jets (M : Model) (D : ℝ) := ∀ p x, |x.1|≤1 → |x.2|≤1 → SiteBounds D (M.site p x)

theorem smooth_jets {D : ℝ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ 3 σ) (h0 : |σ 0|≤D)
    (h1 : ∀ z, |deriv σ z|≤D) (h2 : ∀ z, |deriv (deriv σ) z|≤D)
    (h3 : ∀ z, |deriv (deriv (deriv σ)) z|≤D) : jets (.smooth σ hσ) D :=
  fun _ _ hx hy => smooth_bounds hσ hx hy h0 h1 h2 h3

theorem frozen_jets {D : ℝ} (hD : 1≤D) : jets .frozen D :=
  fun p x hx hy => global_frozen_bounds hD p.2 x ⟨hx,hy⟩

end CircleFiniteWidth.SmoothGoodDynamics
