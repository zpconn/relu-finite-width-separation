module

public import StrataGap
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Orthogonal splitting of the actual training residual at a fixed instant.
All subspaces and critical levels are in the training-output space. -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CircleStrataProjection
open CircleStrataGap
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Negative component of the labels perpendicular to the strong output subspace. -/
def criticalResidual (S : Submodule ℝ V) (y : V) : V := S.starProjection y - y

theorem critical_orthogonal (S : Submodule ℝ V) (y : V) {v : V} (hv : v ∈ S) :
    ⟪criticalResidual S y, v⟫ = 0 := by
  rw [criticalResidual, ← neg_sub y, inner_neg_left,
    S.starProjection_inner_eq_zero y v hv, neg_zero]

/-- Here r+y-w is the sum of all strong outputs and w is the weak output. -/
theorem error_decomposition (S : Submodule ℝ V) {r y w : V} (hs : r + y - w ∈ S) :
    r - criticalResidual S y = S.starProjection r + (w - S.starProjection w) := by
  have h := S.starProjection_eq_self_iff.mpr hs
  rw [map_sub, map_add] at h
  unfold criticalResidual
  linear_combination (norm := abel) -h

/-- Orthogonality removes the first power of the total weak output in the
squared error. This is the cancellation needed for a strict speed gain. -/
theorem square_identity (S : Submodule ℝ V) {r y w : V} (hs : r + y - w ∈ S) :
    ‖r - criticalResidual S y‖ ^ 2 =
      ‖S.starProjection r‖ ^ 2 + ⟪r - criticalResidual S y, w⟫ -
        ⟪S.starProjection r, w⟫ := by
  let u := w - S.starProjection w
  have h₁ : ⟪u, S.starProjection r⟫ = 0 :=
    S.starProjection_inner_eq_zero w _ (S.starProjection_apply_mem r)
  have h₂ : ⟪u, S.starProjection w⟫ = 0 :=
    S.starProjection_inner_eq_zero w _ (S.starProjection_apply_mem w)
  have hw : ⟪u, w⟫ = ‖u‖ ^ 2 := by
    nth_rw 1 [show w = u + S.starProjection w by dsimp [u]; abel]
    rw [inner_add_right, h₂, add_zero, real_inner_self_eq_norm_sq]
  rw [error_decomposition S hs]
  change ‖_ + u‖ ^ 2 = _
  rw [norm_add_sq_real, real_inner_comm u (S.starProjection r), h₁]
  change _ = _ + ⟪S.starProjection r + u, w⟫ - _
  rw [inner_add_left, hw]
  ring

/-- Only those weak strata that couple to the critical residual contribute
to the scalar product with the error. -/
theorem critical_pairing (S : Submodule ℝ V) {r y w j : V}
    (hs : r + y - w ∈ S) (hj : ⟪criticalResidual S y, w - j⟫ = 0) :
    ⟪criticalResidual S y, r - criticalResidual S y⟫ = ⟪criticalResidual S y, j⟫ := by
  have mem : (r - criticalResidual S y) - w ∈ S := by
    rw [show r - criticalResidual S y - w = (r + y - w) - S.starProjection y by
      unfold criticalResidual; abel]
    exact S.sub_mem hs (S.starProjection_apply_mem y)
  have he := critical_orthogonal S y mem
  rw [inner_sub_right] at he hj
  linarith

/-- Before using the powers of speed, the estimate is a pure Hilbert space
identity and Cauchy-Schwarz. The vector j is the weak part that still sees
the critical residual. -/
theorem square_estimate (S : Submodule ℝ V) {r y w j : V}
    (hs : r + y - w ∈ S) (hj : ⟪criticalResidual S y, w - j⟫ = 0) :
    ‖r - criticalResidual S y‖ ^ 2 ≤ ‖S.starProjection r‖ ^ 2 +
      |⟪r, w - j⟫| + ‖j‖ * ‖r - criticalResidual S y‖ +
      ‖S.starProjection r‖ * ‖w‖ := by
  let e := r - criticalResidual S y
  have hg : ⟪e,w-j⟫ = ⟪r,w-j⟫ := by simp [e, inner_sub_left, hj]
  have hw : ⟪e,w⟫ = ⟪e,w-j⟫ + ⟪e,j⟫ := by rw [inner_sub_right]; ring
  have hp := (abs_le.mp (abs_real_inner_le_norm (S.starProjection r) w)).1
  have hc := real_inner_le_norm e j
  rw [square_identity S hs]
  change _ + ⟪e,w⟫ - _ ≤ _ + _ + ‖j‖ * ‖e‖ + _
  rw [hw, hg]
  linarith [le_abs_self ⟪r,w-j⟫, mul_comm ‖e‖ ‖j‖]

/-- The actual loss compared with the level determined by the strong strata.
The assumptions on j,w are instantaneous bounds provided by the grouped
neuron equations. The conclusion is an estimate on the two squared norms. -/
theorem loss_difference {G : ℕ} (S : Submodule ℝ V) {r y w j : V}
    {ν p A F H C J : ℝ} (hν : 0 < ν) (h1 : ν ≤ 1)
    (hp : 1 / 4 ≤ p) (hq : p + gap G ≤ 3 / 8)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hH : 0 ≤ H) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hs : r + y - w ∈ S) (hj : ⟪criticalResidual S y, w - j⟫ = 0)
    (hproj : ‖S.starProjection r‖ ≤ A * ν ^ (1 - p))
    (hweak : ‖w‖ ≤ F * ν ^ (p + gap G))
    (hsize : ‖j‖ ≤ H * ν)
    (hpair : |⟪r, w - j⟫| ≤ C * ν ^ (1 + (p + gap G)))
    (hsmall : |⟪r,j⟫| ≤ J * ν ^ 2) :
    let K := 2 * (A ^ 2 + C + A * F) + H ^ 2
    |‖r‖ ^ 2 - ‖criticalResidual S y‖ ^ 2| ≤
      (K + 2 * (J + H * Real.sqrt K)) * ν ^ (1 + gap G) := by
  let z := criticalResidual S y
  let e := r - z
  let K := 2 * (A ^ 2 + C + A * F) + H ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ht₁ := mul_le_mul hproj hproj (norm_nonneg _) (by positivity)
  have ht₂ := mul_le_mul hproj hweak (norm_nonneg _) (by positivity)
  have hpows : (ν ^ (1-p)) * ν ^ (1-p) = ν ^ (2*(1-p)) := by
    rw [←Real.rpow_add hν]; congr 1; ring
  have hpowm : ν ^ (1-p) * ν ^ (p+gap G) = ν ^ (1+(p+gap G)-p) := by
    rw [←Real.rpow_add hν]; congr 1; ring
  have hraw := square_estimate S hs hj
  change ‖e‖ ^ 2 ≤ _ + _ + ‖j‖ * ‖e‖ + _ at hraw
  have hjE := mul_le_mul_of_nonneg_right hsize (norm_nonneg e)
  have hexp : ‖e‖ ^ 2 ≤ K * ν ^ (1+gap G) := by
    apply residual_square_bound hν h1 hp hq (sq_nonneg A) hC (mul_nonneg hA hF)
    rw [←hpows, ←hpowm]
    nlinarith
  have halfpow : (ν ^ ((1+gap G)/2)) ^ 2 = ν ^ (1+gap G) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]
    congr 1
    push_cast
    ring
  have hnorm : ‖e‖ ≤ Real.sqrt K * ν ^ ((1+gap G)/2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hK, halfpow]
    exact hexp
  have heq : ⟪z,e⟫ = ⟪r,j⟫ - ⟪e,j⟫ := by
    rw [show ⟪z,e⟫ = ⟪z,j⟫ from critical_pairing S hs hj]
    dsimp [e]
    rw [inner_sub_left]
    ring
  have hze : |⟪z,e⟫| ≤ (J + H * Real.sqrt K) * ν ^ (1 + gap G) := by
    apply residual_pairing_bound hν h1 hH (Real.sqrt_nonneg _) hJ hnorm
    rw [heq]
    calc
      _ ≤ |⟪r,j⟫| + |⟪e,j⟫| := abs_sub _ _
      _ ≤ J * ν ^ 2 + ‖e‖ * (H*ν) :=
        add_le_add hsmall ((abs_real_inner_le_norm e j).trans
          (mul_le_mul_of_nonneg_left hsize (norm_nonneg e)))
      _ = _ := by ring
  change |‖r‖ ^ 2 - ‖z‖ ^ 2| ≤ (K + 2 * (J + H * Real.sqrt K)) * _
  have hr : r = z + e := by dsimp [e]; abel
  have hdiff : ‖r‖ ^ 2 - ‖z‖ ^ 2 = ‖e‖ ^ 2 + 2 * ⟪z,e⟫ := by
    nth_rw 1 [hr]; rw [norm_add_sq_real]; ring
  rw [hdiff]
  calc
    _ ≤ |‖e‖ ^ 2| + |2 * ⟪z,e⟫| := abs_add_le _ _
    _ ≤ K * ν ^ (1+gap G) + 2 * ((J + H * Real.sqrt K) * ν ^ (1+gap G)) := by
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    _ = _ := by ring

variable {P ι : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [FiniteDimensional ℝ P]

/-- Output subspace spanned by the ranges of the operators in a subset. -/
def strongSpace (B : ι → P →L[ℝ] V) (T : Finset ι) : Submodule ℝ V :=
  ⨆ g : T, (B g).range

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ P] in
theorem range_le (B : ι → P →L[ℝ] V) {T : Finset ι} {g : ι} (hg : g ∈ T) :
    (B g).range ≤ strongSpace B T :=
  le_iSup (fun i : T => (B i).range) ⟨g,hg⟩

/-- A component orthogonal to every strong output disappears from each
of the associated hidden forces. -/
theorem projected_adjoint (B : ι → P →L[ℝ] V) (T : Finset ι) (r : V) {g : ι} (hg : g ∈ T) :
    (B g).adjoint ((strongSpace B T).starProjection r) = (B g).adjoint r := by
  have hh : r - (strongSpace B T).starProjection r ∈ (B g).rangeᗮ :=
    Submodule.orthogonal_le (range_le B hg) ((strongSpace B T).sub_starProjection_mem_orthogonal r)
  rw [(B g).orthogonal_range] at hh
  change (B g).adjoint (r - _) = 0 at hh
  rw [map_sub, sub_eq_zero] at hh
  exact hh.symm

/-- A finite-dimensional injectivity argument gives a strictly positive
singular gap for each represented subset, including the empty subset. -/
theorem projection_constant_for (B : ι → P →L[ℝ] V) (T : Finset ι) :
    ∃ K : ℝ, 0 < K ∧ ∀ (r : V) (b : ℝ), 0 ≤ b →
      (∀ g ∈ T, ‖(B g).adjoint r‖ ≤ b) → ‖(strongSpace B T).starProjection r‖ ≤ K * b := by
  classical
  let S := strongSpace B T
  let L : S →ₗ[ℝ] (T → P) :=
    LinearMap.pi fun g : T => ((B g).adjoint : V →ₗ[ℝ] P).comp S.subtype
  have hk : LinearMap.ker L = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have hz : L v = 0 := hv
    have ho : (v:V) ∈ Sᗮ := by
      change (v:V) ∈ (⨆ g : T, (B g).range)ᗮ
      rw [←Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro g
      rw [(B g).orthogonal_range]
      exact congrFun hz g
    have hvz : (v:V) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      exact (S.mem_orthogonal _).mp ho _ v.property
    simpa using (Subtype.ext hvz : v = 0)
  obtain ⟨K,hK,hL⟩ := L.exists_antilipschitzWith hk
  refine ⟨K,hK,?_⟩
  intro r b hb hf
  let u : S := S.orthogonalProjectionOnto r
  have hu : ‖u‖ ≤ (K:ℝ) * ‖L u‖ := by
    simpa using hL.le_mul_dist u 0
  have hf' : ‖L u‖ ≤ b := (pi_norm_le_iff_of_nonneg hb).mpr fun g => by
    change ‖(B g).adjoint (S.starProjection r)‖ ≤ b
    rw [projected_adjoint B T r g.property]
    exact hf _ g.property
  exact hu.trans (mul_le_mul_of_nonneg_left hf' hK.le)

variable [Fintype ι]

/-- Geometry is fixed before the width and the instantaneous strong set are
chosen. A single constant controls the strong part for all subsets. -/
theorem uniform_projection_constant (B : ι → P →L[ℝ] V) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : Finset ι) (r : V) (b : ℝ), 0 ≤ b →
      (∀ g ∈ T, ‖(B g).adjoint r‖ ≤ b) → ‖(strongSpace B T).starProjection r‖ ≤ K * b := by
  classical
  choose k hk hproj using projection_constant_for B
  let K := 1 + ∑ T : Finset ι, k T
  have hsum : 0 ≤ ∑ T : Finset ι, k T := Finset.sum_nonneg fun i _ => (hk i).le
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro T r b hb h
  have hle : k T ≤ ∑ U : Finset ι, k U :=
    Finset.single_le_sum (fun U _ => (hk U).le) (Finset.mem_univ T)
  exact (hproj T r b hb h).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hb)

/-- Across all strong subsets, every nonzero residual coupling to a weak
operator has a uniformly positive norm. This uses only a finite minimum. -/
theorem uniform_critical_gap (B : ι → P →L[ℝ] V) (y : V) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ (T : Finset ι) (g : ι),
      (B g).adjoint (criticalResidual (strongSpace B T) y) ≠ 0 →
        γ ≤ ‖(B g).adjoint (criticalResidual (strongSpace B T) y)‖ := by
  obtain ⟨γ,hγ,hγ1,h⟩ := finite_positive_floor (fun i : Finset ι × ι =>
    ‖(B i.2).adjoint (criticalResidual (strongSpace B i.1) y)‖)
  exact ⟨γ,hγ,hγ1,fun T g hg => h (T,g) (norm_pos_iff.mpr hg)⟩

/-- Pointwise stratum quantities supplied by the neural gradient equations.
A stratum with zero amplitude may be included in the index type. -/
structure GroupBounds (B : ι → P →L[ℝ] V) (F : ι → V) (a : ι → ℝ)
    (r : V) (D M n ν : ℝ) : Prop where
  amplitude : ∀ g, 0 ≤ a g
  represented : ∀ g, F g ∈ (B g).range
  force : ∀ g, a g * ‖(B g).adjoint r‖ ≤ D * ν
  pairing : ∀ g, |⟪r, F g⟫| ≤ n * a g * ν
  output : ∀ g, a g ≤ 1 → ‖F g‖ ≤ M * a g

/-- A single bound for summing any subset of the finite stratum outputs. -/
private theorem sum_norm_bound {E : Type*} [SeminormedAddCommGroup E]
    (T : Finset ι) (f : ι → E) {b : ℝ} (hb : 0 ≤ b) (hf : ∀ g ∈ T, ‖f g‖ ≤ b) :
    ‖∑ g ∈ T, f g‖ ≤ Fintype.card ι * b := by
  calc
    _ ≤ ∑ g ∈ T, ‖f g‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ T, b := Finset.sum_le_sum hf
    _ = T.card * b := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_le_univ) hb

omit [Fintype ι] in
/-- Product-of-power bound for each strong group. -/
theorem strong_force {B : ι → P →L[ℝ] V} {F : ι → V} {a : ι → ℝ}
    {r : V} {D M n ν p : ℝ} (h : GroupBounds B F a r D M n ν)
    (hν : 0 < ν) {g : ι} (hs : ν ^ p ≤ a g) :
    ‖(B g).adjoint r‖ ≤ D * ν ^ (1-p) := by
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hν p)
  calc
    _ ≤ a g * ‖(B g).adjoint r‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ ≤ D * ν := h.force g
    _ = ν ^ p * (D * ν ^ (1-p)) := by
      rw [mul_left_comm, ←Real.rpow_add hν, show p+(1-p)=1 by ring, Real.rpow_one]

/-- Bounds on the projected residual and on the whole weak output, followed
by a bound on the real output residual relative to the critical residual. -/
theorem first_estimates [DecidableEq ι] {B : ι → P →L[ℝ] V} {F : ι → V} {a : ι → ℝ}
    {r y : V} {D M n ν p q K : ℝ} (h : GroupBounds B F a r D M n ν)
    (T : Finset ι) (hν : 0 < ν) (h1 : ν ≤ 1) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hq : 0 ≤ q) (hpq : q ≤ 1-p) (hr : r = ∑ g, F g - y)
    (hstr : ∀ g ∈ T, ν ^ p ≤ a g) (hwk : ∀ g ∈ Tᶜ, a g ≤ ν ^ q)
    (hgeom : ∀ b : ℝ, 0 ≤ b → (∀ g ∈ T, ‖(B g).adjoint r‖ ≤ b) →
      ‖(strongSpace B T).starProjection r‖ ≤ K*b) :
    let S := strongSpace B T
    let w := ∑ g ∈ Tᶜ, F g
    (r + y - w ∈ S) ∧ ‖S.starProjection r‖ ≤ (K*D) * ν ^ (1-p) ∧
      ‖w‖ ≤ (Fintype.card ι * M) * ν ^ q ∧
      ‖r - criticalResidual S y‖ ≤ (K*D + Fintype.card ι*M) * ν ^ q := by
  classical
  let S := strongSpace B T
  let w := ∑ g ∈ Tᶜ, F g
  have hs : r + y - w ∈ S := by
    rw [hr]
    have hsum := T.sum_add_sum_compl F
    have heq : (∑ g, F g) - y + y - w = ∑ g ∈ T, F g := by dsimp [w]; rw [sub_add_cancel]; exact sub_eq_of_eq_add hsum.symm
    rw [heq]
    exact S.sum_mem fun i hi => range_le B hi (h.represented i)
  have hpr : ‖S.starProjection r‖ ≤ (K*D)*ν^(1-p) := by
    rw [mul_assoc]
    exact hgeom _ (by positivity) (fun i hi => strong_force h hν (hstr _ hi))
  have hw : ‖w‖ ≤ (Fintype.card ι*M)*ν^q := by
    rw [mul_assoc]
    apply sum_norm_bound _ _ (by positivity)
    intro g hg
    have hq1 := Real.rpow_le_one hν.le h1 hq
    exact (h.output g ((hwk _ hg).trans hq1)).trans
      (mul_le_mul_of_nonneg_left (hwk _ hg) hM)
  refine ⟨hs,hpr,hw,?_⟩
  rw [error_decomposition S hs, ←Submodule.starProjection_orthogonal_val]
  apply (norm_add_le _ _).trans
  have hwp : ‖Sᗮ.starProjection w‖ ≤ ‖w‖ := Sᗮ.norm_starProjection_apply_le w
  have hpm := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hν h1 hpq)
    (mul_nonneg hK hD)
  change ‖S.starProjection r‖ + ‖Sᗮ.starProjection w‖ ≤ _
  linarith

omit [Fintype ι] in
/-- On a weak stratum with a nonzero critical force, the true force remains
at least γ/2 while the residual perturbation is small enough. -/
theorem coupled_amplitude {B : ι → P →L[ℝ] V} {F : ι → V} {a : ι → ℝ}
    {r z : V} {D M n ν γ : ℝ} (h : GroupBounds B F a r D M n ν) (hγ : 0 < γ)
    {g : ι} (hlarge : γ ≤ ‖(B g).adjoint z‖)
    (hclose : ‖(B g).adjoint‖ * ‖r-z‖ ≤ γ/2) :
    a g ≤ (2*D/γ)*ν := by
  have hchange : ‖(B g).adjoint r - (B g).adjoint z‖ ≤ γ/2 := by
    rw [←map_sub]
    exact ((B g).adjoint.le_opNorm _).trans hclose
  have hd := norm_sub_norm_le ((B g).adjoint z) ((B g).adjoint r)
  rw [norm_sub_rev] at hd
  have hn : γ/2 ≤ ‖(B g).adjoint r‖ := by linarith
  have hz := (mul_le_mul_of_nonneg_left hn (h.amplitude g)).trans (h.force g)
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
  linarith

/-- A weak group with zero critical force has output orthogonal to the
critical residual. This uses the actual group operator range. -/
theorem inner_zero_of_adjoint_zero (B : P →L[ℝ] V) {u z : V}
    (hu : u ∈ B.range) (hz : B.adjoint z = 0) : ⟪z,u⟫ = 0 := by
  obtain ⟨v,rfl⟩ := hu
  change ⟪z,B v⟫ = 0
  rw [← B.adjoint_inner_left, hz, inner_zero_left]

/-- Second weak split, into the groups whose force at the critical level
vanishes and those with a nonzero force. The result supplies precisely the
orthogonality, mixed product and small-size inputs to the loss estimate. -/
theorem weak_estimates [DecidableEq ι] {B : ι → P →L[ℝ] V} {F : ι → V} {a : ι → ℝ}
    {r z : V} {D M n ν q γ : ℝ} (h : GroupBounds B F a r D M n ν)
    (W : Finset ι) (hν : 0 < ν) (h1 : ν ≤ 1) (hM : 0 ≤ M) (hn : 0 ≤ n)
    (hD : 0 ≤ D) (hγ : 0 < γ) (hq : 0 ≤ q)
    (hw : ∀ g ∈ W, a g ≤ ν ^ q)
    (hg : ∀ g ∈ W, (B g).adjoint z ≠ 0 → γ ≤ ‖(B g).adjoint z‖)
    (hc : ∀ g ∈ W, ‖(B g).adjoint‖ * ‖r-z‖ ≤ γ/2) :
    ∃ j : V, let w := ∑ g ∈ W, F g
      ⟪z,w-j⟫ = 0 ∧
      ‖j‖ ≤ (Fintype.card ι * M * (2*D/γ)) * ν ∧
      |⟪r,w-j⟫| ≤ (Fintype.card ι * n) * ν ^ (1+q) ∧
      |⟪r,j⟫| ≤ (Fintype.card ι * n * (2*D/γ)) * ν ^ 2 := by
  classical
  let J := W.filter (fun g => (B g).adjoint z ≠ 0)
  let Z := W \ J
  let j := ∑ g ∈ J, F g
  have hJ : J ⊆ W := Finset.filter_subset _ _
  have hZ : Z ⊆ W := Finset.sdiff_subset
  have wh : (∑ g ∈ W, F g) - j = ∑ g ∈ Z, F g := by
    have heq := Finset.sum_sdiff hJ (f := F)
    exact eq_sub_of_add_eq heq |>.symm
  have hi {g} (hmem : g ∈ J) : a g ≤ (2*D/γ)*ν := by
    apply coupled_amplitude h hγ (hg _ (hJ hmem) (Finset.mem_filter.mp hmem).2)
    exact hc _ (hJ hmem)
  refine ⟨j,?_,?_,?_,?_⟩
  · rw [wh,inner_sum]
    apply Finset.sum_eq_zero
    intro g hgZ
    apply inner_zero_of_adjoint_zero (B g) (h.represented g)
    by_contra bad
    exact (Finset.mem_sdiff.mp hgZ).2 (Finset.mem_filter.mpr ⟨hZ hgZ,bad⟩)
  · have hnorm : ‖j‖ ≤ Fintype.card ι * (M * ((2*D/γ)*ν)) := by
      apply sum_norm_bound J F (by positivity)
      intro g hgJ
      exact (h.output g ((hw g (hJ hgJ)).trans (Real.rpow_le_one hν.le h1 hq))).trans
        (mul_le_mul_of_nonneg_left (hi hgJ) hM)
    linarith
  · rw [wh,inner_sum]
    have qb : ∀ g ∈ Z, ‖⟪r,F g⟫‖ ≤ n * (ν^q) * ν := by
      intro g hgZ
      exact (h.pairing g).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hw g (hZ hgZ)) hn) hν.le)
    have hbound := sum_norm_bound Z (fun g => ⟪r,F g⟫) (by positivity) qb
    rw [Real.norm_eq_abs] at hbound
    rw [Real.rpow_add hν,Real.rpow_one]
    linarith
  · dsimp [j]; rw [inner_sum]
    have qb : ∀ g ∈ J, ‖⟪r,F g⟫‖ ≤ n * ((2*D/γ)*ν) * ν := by
      intro g hgJ
      exact (h.pairing g).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hi hgJ) hn) hν.le)
    have hbound := sum_norm_bound J (fun g => ⟪r,F g⟫) (by positivity) qb
    rw [Real.norm_eq_abs] at hbound
    linarith

/-- Fixed geometric constants. None of them depends on a network realization,
the width, or which subset of the stratum operators is currently strong. -/
structure Geometry (B : ι → P →L[ℝ] V) (y : V) where
  frame : ℝ
  op : ℝ
  separation : ℝ
  frame_pos : 0 < frame
  op_pos : 0 < op
  separation_pos : 0 < separation
  separation_le : separation ≤ 1
  operator : ∀ g, ‖(B g).adjoint‖ ≤ op
  projection : ∀ (T : Finset ι) (r : V) (b : ℝ), 0 ≤ b →
    (∀ g ∈ T, ‖(B g).adjoint r‖ ≤ b) →
      ‖(strongSpace B T).starProjection r‖ ≤ frame * b
  coupling : ∀ (T : Finset ι) (g : ι), (B g).adjoint (criticalResidual (strongSpace B T) y) ≠ 0 →
    separation ≤ ‖(B g).adjoint (criticalResidual (strongSpace B T) y)‖

/-- Fixed grid existence requires only finitely many ranges and finite-dimensional linear algebra. -/
theorem fixed_geometry (B : ι → P →L[ℝ] V) (y : V) : Nonempty (Geometry B y) := by
  classical
  obtain ⟨K,hK,k⟩ := uniform_projection_constant B
  obtain ⟨γ,hγ,hγ1,g⟩ := uniform_critical_gap B y
  let op := 1 + ∑ i, ‖(B i).adjoint‖
  have h0 : 0 ≤ ∑ i, ‖(B i).adjoint‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨⟨K,op,γ,hK,by dsimp [op]; linarith,hγ,hγ1,?_,k,g⟩⟩
  intro i
  have hle : ‖(B i).adjoint‖ ≤ ∑ j, ‖(B j).adjoint‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (B j).adjoint) (Finset.mem_univ i)
  dsimp [op]
  linarith

/-- The set that enters the path-length integral. It is chosen before the
trajectory and is shared by all widths. -/
def levels (B : ι → P →L[ℝ] V) (y : V) (n : ℝ) : Finset ℝ := by
  classical
  exact insert 0 (Finset.univ.image (fun T : Finset ι => ‖criticalResidual (strongSpace B T) y‖^2/(2*n)))

variable {B : ι → P →L[ℝ] V} {y : V}

/-- Its fourth power is the small-speed threshold. Its reciprocal is affine
in the amplitude and force bounds for a fixed grid. -/
def cutoffRoot (geometry : Geometry B y) (D M : ℝ) : ℝ :=
  geometry.separation / (2 * (1 + geometry.op * (geometry.frame*D + Fintype.card ι*M)))

theorem cutoffRoot_bounds (geometry : Geometry B y) {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) :
    0 < cutoffRoot geometry D M ∧ cutoffRoot geometry D M ≤ 1 := by
  have hk := geometry.frame_pos
  have ho := geometry.op_pos
  have hg := geometry.separation_pos
  have hγ1 := geometry.separation_le
  unfold cutoffRoot
  have h : 0 ≤ geometry.op * (geometry.frame*D + Fintype.card ι*M) := by positivity
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith

/-- Polynomial coefficient for the gradient inequality in the small-speed
range. All denominators in this expression are fixed positive geometry. -/
def gradientFactor (geometry : Geometry B y) (D M n : ℝ) : ℝ :=
  let G : ℝ := Fintype.card ι
  let A := geometry.frame * D
  let F := G * M
  let H := G * M * (2*D / geometry.separation)
  let J := G * n * (2*D / geometry.separation)
  let K := 2*(A^2 + G*n + A*F) + H^2
  1 + K + 2*(J + H*(1+K))

/-- Complete finite-stratum gradient inequality for the physical small-speed
range. The loss levels are squared distances to actual strong output ranges.
Only the four grouped force, pairing, membership, and output bounds enter. -/
theorem small_speed_level (geometry : Geometry B y) {F : ι → V} {a : ι → ℝ}
    {r : V} {D M n ν : ℝ} (bounds : GroupBounds B F a r D M n ν)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hn : 1 ≤ 2*n) (hr : r = ∑ g, F g - y)
    (hν : 0 < ν) (hcut : ν ≤ cutoffRoot geometry D M ^ 4) :
    ∃ c ∈ levels B y n, |‖r‖ ^ 2 / (2*n) - c| ^ lossPower (Fintype.card ι) ≤
      gradientFactor geometry D M n * ν := by
  classical
  let G : ℝ := Fintype.card ι
  let A := geometry.frame*D
  let W := G*M
  let H := G*M*(2*D/geometry.separation)
  let J := G*n*(2*D/geometry.separation)
  let K := 2*(A^2 + G*n + A*W) + H^2
  have hn' : 0 ≤ n := by linarith
  have hKf := geometry.frame_pos
  have hOp := geometry.op_pos
  have hγ := geometry.separation_pos
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have hA : 0 ≤ A := mul_nonneg hKf.le hD
  have hW : 0 ≤ W := mul_nonneg hG hM
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨hcutpos,hcutle⟩ := cutoffRoot_bounds geometry hD hM
  have hν1 : ν ≤ 1 := hcut.trans (pow_le_one₀ hcutpos.le hcutle)
  have hquarter : ν ^ (1/4:ℝ) ≤ cutoffRoot geometry D M := by
    have h := Real.rpow_le_rpow hν.le hcut (by norm_num : 0 ≤ (1/4:ℝ))
    convert h using 1
    rw [←Real.rpow_natCast, ← Real.rpow_mul hcutpos.le]
    norm_num
  obtain ⟨p,hp,hq,hgap⟩ := exists_power_gap_fintype a hν hν1
  let q := p + gap (Fintype.card ι)
  let T := Finset.univ.filter fun g => ν ^ p ≤ a g
  let S := strongSpace B T
  let z := criticalResidual S y
  let w := ∑ g ∈ Tᶜ, F g
  have hs : ∀ g ∈ T, ν ^ p ≤ a g := fun _ h => (Finset.mem_filter.mp h).2
  have hw : ∀ g ∈ Tᶜ, a g ≤ ν ^ q := by
    intro g hg
    exact (hgap g).resolve_left fun hh => Finset.mem_compl.mp hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  have hd := gap_pos (Fintype.card ι)
  have hqpos : 0 ≤ q := by dsimp [q]; linarith
  have hb : q ≤ 1-p := by dsimp [q]; linarith
  obtain ⟨hmem,hproj,hweak,herr⟩ := first_estimates bounds T hν hν1 hD hM hKf.le hqpos hb hr hs hw (geometry.projection T r)
  have hclose : ∀ g, ‖(B g).adjoint‖ * ‖r-z‖ ≤ geometry.separation / 2 := by
    intro g
    have hpow : ν ^ q ≤ cutoffRoot geometry D M :=
      (Real.rpow_le_rpow_of_exponent_ge hν hν1 (show (1/4:ℝ) ≤ q by dsimp [q]; linarith)).trans hquarter
    have hclose' := (geometry.operator g)
    have hden : 0 < 2*(1+geometry.op*(A+W)) := by positivity
    have hroot : (2*(1+geometry.op*(A+W)))*cutoffRoot geometry D M = geometry.separation := by
      change _*(_/_) = _
      exact mul_div_cancel₀ _ (ne_of_gt hden)
    calc
      _ ≤ geometry.op * ((A+W)*ν^q) := mul_le_mul hclose' herr (norm_nonneg _) (by positivity)
      _ ≤ geometry.op * ((A+W)*cutoffRoot geometry D M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) hOp.le
      _ ≤ _ := by nlinarith
  obtain ⟨j,hgood,hjs,hjp,hjj⟩ := weak_estimates bounds Tᶜ hν hν1 hM hn' hD hγ hqpos hw
    (fun i _ => geometry.coupling T i) (fun i _ => hclose i)
  have hfinal := loss_difference S hν hν1 hp hq hA hW hH (mul_nonneg hG hn') hJ hmem hgood hproj hweak hjs hjp hjj
  change |‖r‖^2-‖z‖^2| ≤ (K + 2*(J+H*Real.sqrt K))*ν^(1+gap (Fintype.card ι)) at hfinal
  have hsqrt : Real.sqrt K ≤ 1+K := by
    nlinarith [Real.sq_sqrt hK,sq_nonneg (Real.sqrt K-1)]
  have hev : 1 ≤ gradientFactor geometry D M n := by
    change 1 ≤ 1 + K + 2*(J+H*(1+K))
    nlinarith [mul_nonneg hH (show 0≤1+K by linarith)]
  have hconst : K+2*(J+H*Real.sqrt K) ≤ gradientFactor geometry D M n := by
    change _ ≤ 1+K+2*(J+H*(1+K))
    linarith [mul_le_mul_of_nonneg_left hsqrt hH]
  have hraw : |‖r‖^2/(2*n) - ‖z‖^2/(2*n)| ≤ gradientFactor geometry D M n * ν^(1+gap (Fintype.card ι)) := by
    rw [←sub_div,abs_div,abs_of_pos (by linarith : 0<2*n)]
    apply (div_le_self (abs_nonneg _) hn).trans
    exact hfinal.trans (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hν.le _))
  refine ⟨‖z‖^2/(2*n),Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨T,Finset.mem_univ _,rfl⟩),?_⟩
  have hg := defect_to_speed (Fintype.card ι) (abs_nonneg _) (by linarith : 0 ≤ gradientFactor geometry D M n) hν.le hraw
  apply hg.trans
  apply mul_le_mul_of_nonneg_right _ hν.le
  simpa using Real.rpow_le_rpow_of_exponent_le hev (lossPower_mem_Ioo (Fintype.card ι)).2.le

/-- Explicit width dependence. If the two physical amplitude bounds grow at
most linearly with R, the gradient prefactor grows at most as R⁶. -/
theorem gradientFactor_scale (geo : Geometry B y) {D M d b n R : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hd : 0 ≤ d) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (hR : 1 ≤ R) (hdR : D ≤ d*R) (hbR : M ≤ b*R) :
    gradientFactor geo D M n ≤ gradientFactor geo d b n * R^6 := by
  let G : ℝ := Fintype.card ι
  let A := fun x : ℝ => geo.frame*x
  let F := fun x : ℝ => G*x
  let k := 2/geo.separation
  let H := fun x v : ℝ => G*v*(k*x)
  let J := fun x : ℝ => G*n*(k*x)
  let K := fun x v : ℝ => 2*((A x)^2 + G*n + (A x)*(F v)) + (H x v)^2
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have hFr := geo.frame_pos.le
  have hγ := geo.separation_pos
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hR0 : 0 ≤ R := by linarith
  have hA := fun {x : ℝ} (hx : 0 ≤ x) => show 0 ≤ A x from mul_nonneg hFr hx
  have hF := fun {x : ℝ} (hx : 0 ≤ x) => show 0 ≤ F x from mul_nonneg hG hx
  have hH := fun {x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) =>
    show 0 ≤ H x v from mul_nonneg (hF hv) (mul_nonneg hk hx)
  have hJ := fun {x : ℝ} (hx : 0 ≤ x) =>
    show 0 ≤ J x from mul_nonneg (mul_nonneg hG hn) (mul_nonneg hk hx)
  have hK := fun {x v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) =>
    show 0 ≤ K x v by dsimp [K]; nlinarith [mul_nonneg (hA hx) (hF hv),sq_nonneg (A x),sq_nonneg (H x v),mul_nonneg hG hn]
  have ha : A D ≤ A d*R := by simpa [A,mul_assoc] using mul_le_mul_of_nonneg_left hdR hFr
  have hf : F M ≤ F b*R := by simpa [F,mul_assoc] using mul_le_mul_of_nonneg_left hbR hG
  have hh : H D M ≤ H d b * R^2 := by
    dsimp [H]
    calc
      _ ≤ (G*(b*R))*(k*(d*R)) := by gcongr
      _ = _ := by ring
  have hj : J D ≤ J d*R := by
    dsimp [J]
    calc
      _ ≤ G*n*(k*(d*R)) := by gcongr
      _ = _ := by ring
  have r14 : 1 ≤ R^4 := one_le_pow₀ hR
  have r16 : 1 ≤ R^6 := one_le_pow₀ hR
  have r24 : R^2 ≤ R^4 := pow_le_pow_right₀ hR (by decide)
  have r46 : R^4 ≤ R^6 := pow_le_pow_right₀ hR (by decide)
  have r16' : R ≤ R^6 := by simpa using (pow_le_pow_right₀ hR (by decide : 1≤6))
  have high : K D M ≤ K d b*R^4 := by
    have t₁ : (A D)^2 ≤ (A d)^2*R^4 := calc
      _ ≤ (A d*R)^2 := (sq_le_sq₀ (hA hD) (mul_nonneg (hA hd) hR0)).mpr ha
      _ = (A d)^2*R^2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left r24 (sq_nonneg _)
    have t₂ : G*n ≤ G*n*R^4 := by simpa using (mul_le_mul_of_nonneg_left r14 (mul_nonneg hG hn))
    have t₃ : A D * F M ≤ (A d * F b)*R^4 := calc
      _ ≤ (A d*R)*(F b*R) := mul_le_mul ha hf (hF hM) (mul_nonneg (hA hd) hR0)
      _ = (A d * F b)*R^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r24 (mul_nonneg (hA hd) (hF hb))
    have t₄ := (sq_le_sq₀ (hH hD hM) (mul_nonneg (hH hd hb) (sq_nonneg R))).mpr hh
    dsimp [K]
    nlinarith
  have ht : H D M*(1+K D M) ≤ H d b*(1+K d b)*R^6 := calc
    _ ≤ (H d b*R^2)*((1+K d b)*R^4) :=
      mul_le_mul hh (by nlinarith) (by linarith [hK hD hM]) (mul_nonneg (hH hd hb) (sq_nonneg R))
    _ = _ := by ring
  have heq (x v : ℝ) : gradientFactor geo x v n = 1 + K x v + 2*(J x + H x v*(1+K x v)) := by
    dsimp [gradientFactor,K,A,F,H,J,k,G]
    ring
  rw [heq,heq]
  nlinarith [mul_le_mul_of_nonneg_left r46 (hK hd hb),mul_le_mul_of_nonneg_left r16' (hJ hd)]

/-- The reciprocal speed threshold in the integrable path-length estimate
has degree four under the same linear amplitude bounds. -/
theorem cutoff_inverse_scale (geo : Geometry B y) {D M d b R : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hR : 1 ≤ R) (hdR : D ≤ d*R) (hbR : M ≤ b*R) :
    (cutoffRoot geo D M ^ 4)⁻¹ ≤ (cutoffRoot geo d b ^ 4)⁻¹ * R^4 := by
  have ho := geo.op_pos
  have hf := geo.frame_pos
  have hs := geo.separation_pos
  have eqn (x v : ℝ) : (cutoffRoot geo x v ^ 4)⁻¹ =
      ((2*(1+geo.op*(geo.frame*x+Fintype.card ι*v)))/geo.separation)^4 := by
    rw [← inv_pow,cutoffRoot,inv_div]
  rw [eqn,eqn,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs]
  calc
    _ ≤ 2*(1+geo.op*(geo.frame*(d*R)+Fintype.card ι*(b*R))) := by gcongr
    _ ≤ _ := by nlinarith

end CircleStrataProjection
