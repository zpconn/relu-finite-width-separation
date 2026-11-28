module
public import ReLUImmediate
public import ReLUThreeRegular
import all NGridIdentification
import all N3RateData
import all KappaPathTrace
import all MeshPhysical
import all MixedTransport
import Mathlib.Tactic

/-! A deterministic coefficient for the physical immediate-release rule on each
odd mixed-target grid. Its value is independent of the sign of each release. -/
@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory CircleFiniteMesh CircleKappaLargeGrid CircleKappaGate CircleKappa
open scoped Topology
namespace CircleFiniteWidth.ReLUMixedCanonical
open ReLUMixedCoefficient ReLUImmediate ReLUResonance

/-- At the slow three-node central face a true path leaves the interface
immediately after the common zero. Both exit sides are permitted. -/
def Selected {N : ℕ} {τ : ℝ} (f : MeshPaths N τ) : Prop :=
  ∀ (i : Fin N) (d : Bool), N=3 → τ=1/2 → speed N i d=0 →
    ∀ t, zeroTime (rate0 N τ) (rate1 N τ)<t → ∀ z, (f i d).xm z t≠0

private theorem rates_pos {N : ℕ} (hn : 3≤N) (ho : Odd N) {τ : ℝ} (ht : τ=1/2 ∨ τ=2) :
    0<rate0 N τ ∧ 0<rate1 N τ := by
  by_cases h : 5≤N
  · obtain ⟨s,f⟩ := rate_order h ho
    rcases ht with e|e <;> subst τ
    · exact ⟨s.1.trans_le s.2,s.1⟩
    · exact ⟨f.1.trans_le f.2,f.1⟩
  have n : N=3 := by obtain ⟨k,hk⟩ := ho;omega
  subst N
  rw [(n3_rates _).1,(n3_rates _).2]
  rcases ht with e|e <;> subst τ
  · obtain ⟨a,_,b,_,_⟩ := N3RateData.slow_bounds;exact ⟨by linarith,by linarith⟩
  · obtain ⟨a,_,b,_,_⟩ := N3RateData.fast_bounds;exact ⟨by linarith,by linarith⟩

private theorem slow_gap : rate1 3 (1/2)<rate0 3 (1/2) := by
  rw [(n3_rates _).1,(n3_rates _).2]
  obtain ⟨a,_,_,b,_⟩ := N3RateData.slow_bounds;linarith

private theorem center {i : Fin 3} {d : Bool} (hc : speed 3 i d=0) : cos (angle 3 i)= -1/2 := by
  obtain ⟨q,c⟩ := n3_geometry i d
  rw [c] at hc
  rw [q]
  generalize h : threeClass i d=j at hc ⊢
  fin_cases j <;> norm_num at *

/-- Borel characteristics and Borel gates exist on all faces at both rates.
The exceptional common-zero rule holds simultaneously across the mesh. -/
theorem exists_selected {N : ℕ} (hn : 3≤N) (ho : Odd N) {τ : ℝ} (ht : τ=1/2 ∨ τ=2) :
    ∃ f : MeshPaths N τ, Selected f ∧
      ∀ i d, Measurable (f i d).xp.uncurry ∧ Measurable (f i d).xm.uncurry := by
  have n : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  obtain ⟨ha,hb⟩ := rates_pos hn ho ht
  have face (i : Fin N) (d : Bool) :
      ∃ f : PathFamily N (rate0 N τ) (rate1 N τ) (cos (angle N i)) (speed N i d),
        (N=3 → τ=1/2 → speed N i d=0 → ∀ t,zeroTime (rate0 N τ) (rate1 N τ)<t → ∀ z,f.xm z t≠0) ∧
          Measurable f.xp.uncurry ∧ Measurable f.xm.uncurry := by
    by_cases e : N=3 ∧ τ=1/2 ∧ speed N i d=0
    · obtain ⟨rfl,rfl,e⟩ := e
      rw [center e,e]
      obtain ⟨f,fi,fx,fy⟩ := exists_immediate hb slow_gap
      exact ⟨f,fun _ _ _ => fi,fx,fy⟩
    · obtain ⟨f,fx,fy⟩ := ReLUFaceExistence.exists_family n ha.le hb.le (cos (angle N i)) (speed N i d)
      exact ⟨f,fun u v w => (e ⟨u,v,w⟩).elim,fx,fy⟩
  choose p hp using face
  exact ⟨p,fun i d => (hp i d).1,fun i d => (hp i d).2⟩

private theorem three_flux {τ : ℝ} (rate : τ=1/2 ∨ τ=2) (f g : MeshPaths 3 τ) (fs : Selected f) (gs : Selected g)
    (i : Fin 3) (d : Bool) : nodeFlux f i d =ᵐ[volume.restrict (Ioi 0)] nodeFlux g i d := by
  by_cases reg : speed 3 i d≠0 ∨ τ=2
  · apply eq_ae_positive
    intro T
    exact flux_equal_window (by norm_num) (cosine_gt_neg_one (by decide : Odd 3) i).ne' (Nat.cast_nonneg T) (f i d) (g i d)
      (ReLUThreeRegular.positions_unique_regular i d rate reg (Nat.cast_nonneg T) (f i d) (g i d))
  push Not at reg
  obtain ⟨zero,nt⟩ := reg
  have st := rate.resolve_right nt
  subst τ
  have go {c C : ℝ} (hc : c= -1/2) (hC : C=0) (p q : PathFamily 3 (rate0 3 (1/2)) (rate1 3 (1/2)) c C)
      (fp : ∀ t,zeroTime (rate0 3 (1/2)) (rate1 3 (1/2))<t → ∀ z,p.xm z t≠0)
      (fq : ∀ t,zeroTime (rate0 3 (1/2)) (rate1 3 (1/2))<t → ∀ z,q.xm z t≠0) :
      (fun t => projected (C*decay (rate1 3 (1/2)) t) (selfVelocity 3 (rate0 3 (1/2)) (rate1 3 (1/2)) c t) (p.gp t) (p.gm t)) =ᵐ[volume.restrict (Ioi 0)]
        (fun t => projected (C*decay (rate1 3 (1/2)) t) (selfVelocity 3 (rate0 3 (1/2)) (rate1 3 (1/2)) c t) (q.gp t) (q.gm t)) := by
    subst c;subst C
    exact flux_unique (rates_pos (by omega : 3≤3) (by decide) (.inl rfl)).2 slow_gap p q fp fq
  exact go (center zero) zero (f i d) (g i d) (fs i d rfl rfl zero) (gs i d rfl rfl zero)

/-- Both rates have selection-independent measured physical coefficients. -/
theorem unique {N : ℕ} (hn : 3≤N) (ho : Odd N) {τ : ℝ} (rate : τ=1/2 ∨ τ=2)
    (f g : MeshPaths N τ) (fs : Selected f) (gs : Selected g) : physicalCoefficient f=physicalCoefficient g := by
  by_cases h : 5≤N
  · rcases rate with e|e <;> subst τ
    · exact coefficient_unique h ho (rate_order h ho).1.2 f g
    · exact coefficient_unique h ho (rate_order h ho).2.2 f g
  have n : N=3 := by obtain ⟨k,hk⟩ := ho;omega
  subst N
  exact coefficient_congr f g (three_flux rate f g fs gs)

def canonical {N : ℕ} (hn : 3≤N) (ho : Odd N) {τ : ℝ} (rate : τ=1/2 ∨ τ=2) : MeshPaths N τ :=
  (exists_selected hn ho rate).choose

theorem canonical_selected {N : ℕ} (hn : 3≤N) (ho : Odd N) {τ : ℝ} (rate : τ=1/2 ∨ τ=2) :
    Selected (canonical hn ho rate) := (exists_selected hn ho rate).choose_spec.1

/-- Physical mixed-target coefficient of the inverse square-root width term.
The normalization includes the factor N multiplying the mesh coefficient. -/
def kappaMixed (N : ℕ) : ℝ := if h : 3≤N ∧ Odd N then
  N*normalizedKappa (canonical h.1 h.2 (.inr rfl)) (canonical h.1 h.2 (.inl rfl)) else 0

theorem realizes {N : ℕ} (hn : 3≤N) (ho : Odd N) (f : MeshPaths N 2) (s : MeshPaths N (1/2))
    (hf : Selected f) (hs : Selected s) : kappaMixed N=N*normalizedKappa f s := by
  rw [kappaMixed,dite_eq_left ⟨hn,ho⟩,normalizedKappa,normalizedKappa,
    unique hn ho (.inr rfl) _ f (canonical_selected hn ho (.inr rfl)) hf,unique hn ho (.inl rfl) _ s (canonical_selected hn ho (.inl rfl)) hs]

theorem positive {N : ℕ} (hn : 3≤N) (ho : Odd N) : 0<kappaMixed N := by
  rw [kappaMixed,dite_eq_left ⟨hn,ho⟩]
  exact mul_pos (by exact_mod_cast (show 0<N by omega)) (all_odd_positive hn ho _ _)

theorem normalized_limit (ε : ℝ) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Odd N → |kappaMixed N/N-continuumPaired|<ε := by
  filter_upwards [eventually_ge_atTop 3,physical_limit ε he] with N hn H ho
  rw [kappaMixed,dite_eq_left ⟨hn,ho⟩,mul_div_cancel_left₀ _ (by exact_mod_cast (show N≠0 by omega))]
  exact H ho _ _

end CircleFiniteWidth.ReLUMixedCanonical
