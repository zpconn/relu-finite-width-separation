module
public import ReLUMixedCoefficient
public import ReLUFacePhysical
public import N3RateData
import all ReLUMixedCoefficient
import all KappaPathTrace
import all NGridIdentification
import all KappaLargeGrid
import all KappaPositive
import all ThroughSelection
import all FiniteKappaMesh
import Mathlib.Tactic

/-! The nonresonant three-node mixed-target faces, including fast-mode order
reversal. On a through-then-repelling branch only one initial label can reach
the origin at the switch. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real CircleKink CircleKappa CircleKappaLargeGrid CircleFiniteMesh CircleThroughSelection
open CircleReLUFaceStability CircleFiniteWidth.ReLUMixedCoefficient
namespace CircleFiniteWidth.ReLUThreeRegular

private theorem initial_threshold {l r X : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hl : Continuous l) (hr : Continuous r) (left : ∀ t ∈ Ioo 0 s, 0<l t)
    (right : ∀ t,0 < r t) (x : Window l r X 0 s 0) (z : X s=0) :
    X 0 = -(∫ u in (0:ℝ)..s,l u) := by
  rcases hs.eq_or_lt with he|hs'
  · subst s;simp [z]
  have nonneg : ∀ t ∈ Icc 0 s,0 ≤ l t := fun t ht =>
    le_on_closure (f:=fun _ => 0) (g:=l) (s:=Ioo 0 s) (fun v hv => (left v hv).le)
      continuousOn_const hl.continuousOn (by rwa [closure_Ioo hs'.ne])
  have negative (t : ℝ) (ht : t∈Ioo 0 s) : X t<0 := by
    have u : t<(t+s)/2 ∧ (t+s)/2<s := ⟨by linarith [ht.2],by linarith [ht.2]⟩
    have h := bridge_positive ht.2 (x.restrict ht.1.le ht.2.le le_rfl) (hl.inf hr).continuousOn
      (fun v hv => le_min (nonneg v ⟨ht.1.le.trans hv.1.le,hv.2⟩) (right v).le)
      ⟨_,⟨u.1.le,u.2.le⟩,lt_min (left _ ⟨ht.1.trans u.1,u.2⟩) (right _)⟩
    simpa only [z] using h
  have eq : ∀ᵐ t ∂volume.restrict (Ioc 0 s), deriv X t=l t := by
    filter_upwards [on_interior,x.ode] with t ht h
    obtain ⟨g,v,hg,hv,he⟩ := h
    rw [hv.deriv,sub_eq_zero.mp (abs_nonpos_iff.mp he)]
    simp [normalVelocity,hg.2.2.1 (negative t ht)]
  have e := integral_congr_ae eq
  rw [←intervalIntegral.integral_of_le hs,←intervalIntegral.integral_of_le hs,x.ac.integral_deriv_eq_sub,z] at e
  linarith

/-- The reverse spectral ordering makes the incoming sign factor nonincreasing. -/
private theorem fast_switch {N a b c C T : ℝ} (hn : 0<N) (hab : a ≤ b) (hT : 0 ≤ T) :
    ∃ s ∈ Icc 0 T, (∀ t ∈ Ioo 0 s,0 < leftV N a b c C t) ∧
      (∀ t ∈ Ioo s T, leftV N a b c C t ≤ 0) := by
  let F := switchFunction N a b c C
  have hm : Antitone F := by
    intro x y hxy
    unfold F switchFunction decay
    apply sub_le_sub_left
    apply exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)]
  have sc (t : ℝ) : 0<decay b t/(2*N) := div_pos (exp_pos _) (by positivity)
  by_cases ini : F 0 ≤ 0
  · exact ⟨0,⟨le_rfl,hT⟩,fun _ h => (lt_asymm h.1 h.2).elim,fun t h => by
      rw [left_factor hn];exact mul_nonpos_of_nonneg_of_nonpos (sc t).le ((hm h.1.le).trans ini)⟩
  let S := {t : ℝ | t∈Icc 0 T ∧ 0<F t}
  have nz : S.Nonempty := ⟨0,⟨le_rfl,hT⟩,lt_of_not_ge ini⟩
  have bd : BddAbove S := ⟨T,fun _ ht => ht.1.2⟩
  have lo := le_csSup bd (show (0:ℝ)∈S from ⟨⟨le_rfl,hT⟩,lt_of_not_ge ini⟩)
  refine ⟨sSup S,⟨lo,csSup_le nz fun _ ht => ht.1.2⟩,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,htv⟩ := exists_lt_of_lt_csSup nz ht.2
    rw [left_factor hn];exact mul_pos (sc t) (hv.2.trans_le (hm htv.le))
  · intro t ht
    rw [left_factor hn];apply mul_nonpos_of_nonneg_of_nonpos (sc t).le
    by_contra! h
    exact (not_lt_of_ge (le_csSup bd (show t∈S from ⟨⟨lo.trans ht.1.le,ht.2.le⟩,h⟩))) ht.1

private theorem through_repel {l r : ℝ → ℝ} {T s : ℝ} (hs : s∈Icc 0 T)
    (hl : Continuous l) (hr : Continuous r) (right : ∀ t,0 < r t)
    (before : ∀ t∈Ioo 0 s,0<l t) (after : ∀ t∈Ioo s T,l t ≤ 0)
    {X Y G H : ℝ → ℝ} (x : Characteristic l r X G) (y : Characteristic l r Y H)
    (ini : X 0=Y 0) (avoid : X 0 ≠ -(∫ u in (0:ℝ)..s,l u)) : EqOn X Y (Icc 0 T) := by
  have first (t : ℝ) (ht : t∈Icc 0 s) : X t=Y t :=
    through_unique ht.1 hl hr (.inl (on_interior.mono (fun u h => before u ⟨h.1,h.2.trans_le ht.2⟩)))
      (of_characteristic x le_rfl ht.1) (of_characteristic y le_rfl ht.1) ini
  have same := first s ⟨hs.1,le_rfl⟩
  have nz : X s≠0 := fun z => avoid (initial_threshold hs.1 hl hr before right (of_characteristic x le_rfl hs.1) z)
  intro t ht
  rcases le_or_gt t s with h|h
  · exact first t ⟨ht.1,h⟩
  have hv : ∀ᵐ u ∂volume.restrict (Ioc s t), l u ≤ 0 ∧ 0 ≤ r u :=
    on_interior.mono (fun u hu => ⟨after u ⟨hu.1,hu.2.trans_le ht.2⟩,(right u).le⟩)
  have lim := repelling_convergence (X:=fun _ => X) (Y:=Y) (E:=fun _ => 0) h.le hl hr hv (same ▸ nz)
    (fun _ => of_characteristic x hs.1 h.le) (of_characteristic y hs.1 h.le) (fun _ => le_rfl) tendsto_const_nhds
    (same ▸ tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds lim

private theorem forward_fast {N a b c C T : ℝ} (hn : 0<N) (hab : a ≤ b) (ht : 0 ≤ T) (gap : |c|/(2*N)<C) :
    ∃ k : ℝ,∀ {X Y G H}, Characteristic (leftV N a b c C) (rightV N a b c C) X G →
      Characteristic (leftV N a b c C) (rightV N a b c C) Y H → X 0=Y 0 → X 0 ≠ k → EqOn X Y (Icc 0 T) := by
  obtain ⟨s,hs,bef,aft⟩ := fast_switch (c:=c) (C:=C) hn hab ht
  refine ⟨_,fun x y ini nz => through_repel hs (by unfold leftV selfVelocity decay;fun_prop)
    (by unfold rightV selfVelocity decay;fun_prop) (right_positive hn gap a b) bef aft x y ini nz⟩

private theorem fast_unique {N a b c C T : ℝ} (hn : 0<N) (hab : a ≤ b) (ht : 0 ≤ T) (gap : |c|/(2*N)< |C|)
    (f g : PathFamily N a b c C) : ∀ᵐ z : ℝ, EqOn (f.xp z) (g.xp z) (Icc 0 T) ∧ EqOn (f.xm z) (g.xm z) (Icc 0 T) := by
  rcases le_or_gt 0 C with h|h
  · rw [abs_of_nonneg h] at gap
    obtain ⟨k,hk⟩ := forward_fast hn hab ht gap
    filter_upwards [volume.ae_ne k] with z hz
    refine ⟨hk (f.pos z) (g.pos z) ((f.xp0 z).trans (g.xp0 z).symm) (by rwa [f.xp0]),?_⟩
    intro t hmem
    exact negative_unique hn gap hmem.1 (f.neg z) (g.neg z) ((f.xm0 z).trans (g.xm0 z).symm)
  · rw [abs_of_neg h] at gap
    obtain ⟨k,hk⟩ := forward_fast hn hab ht gap
    filter_upwards [volume.ae_ne (-k)] with z hz
    have le : leftV N a b c (-C)=fun t => -rightV N a b c C t := funext fun t => (opposite_orientation N a b c C t).1
    have re : rightV N a b c (-C)=fun t => -leftV N a b c C t := funext fun t => (opposite_orientation N a b c C t).2
    have xp (p : PathFamily N a b c C) : Characteristic (leftV N a b c (-C)) (rightV N a b c (-C))
        (fun t => -p.xp z t) (fun t => 1-p.gp t z) := by rw [le,re];exact reflect_characteristic (p.pos z)
    have xm (p : PathFamily N a b c C) : Characteristic (fun t => -leftV N a b c (-C) t) (fun t => -rightV N a b c (-C) t)
        (fun t => -p.xm z t) (fun t => 1-p.gm t z) := by simpa only [le,re,neg_neg] using! reflect_characteristic (p.neg z)
    have p := hk (xp f) (xp g) (by simp [f.xp0,g.xp0]) (by simp [f.xp0];exact fun he => hz (neg_eq_iff_eq_neg.mp he))
    refine ⟨fun t hmem => neg_inj.mp (p hmem),?_⟩
    intro t hmem
    exact neg_inj.mp (negative_unique hn gap hmem.1 (xm f) (xm g) (by simp [f.xm0,g.xm0]))

private theorem zero_fast {a b c T : ℝ} (hab : a ≤ b) (hc : -1 ≤ c) {z : ℝ} (hz : z≠0)
    (f g : PathFamily 3 a b c 0) :
    EqOn (f.xp z) (g.xp z) (Icc 0 T) ∧ EqOn (f.xm z) (g.xm z) (Icc 0 T) := by
  have sides (t : ℝ) (ht : 0 ≤ t) : leftV 3 a b c 0 t ≤ 0 ∧ 0 ≤ rightV 3 a b c 0 t := by
    have ord : decay b t ≤ decay a t := by unfold decay;rw [exp_le_exp];nlinarith [mul_nonneg (sub_nonneg.mpr hab) ht]
    have ge := mul_le_mul_of_nonneg_right hc (show 0 ≤ decay b t from (exp_pos _).le)
    have v : 0 ≤ selfVelocity 3 a b c t := by unfold selfVelocity;linarith
    simp only [leftV,rightV,zero_mul,zero_sub,zero_add]
    exact ⟨by linarith,by linarith⟩
  constructor
  · intro t ht
    exact repelling_unique ht.1 (fun u hu => sides u hu.1.le) (f.pos z) (g.pos z)
      ((f.xp0 z).trans (g.xp0 z).symm) (by rwa [f.xp0])
  · intro t ht
    have lim := inward_convergence (Y:=g.xm z) (X:=fun _ => f.xm z) (E:=fun _ => 0) ht.1
      (show Continuous (fun u => -leftV 3 a b c 0 u) by unfold leftV selfVelocity decay;fun_prop)
      (show Continuous (fun u => -rightV 3 a b c 0 u) by unfold rightV selfVelocity decay;fun_prop)
      (on_interior.mono (fun u hu => neg_le_neg ((sides u hu.1.le).1.trans (sides u hu.1.le).2)))
      (fun _ => of_characteristic (f.neg z) le_rfl ht.1) (of_characteristic (g.neg z) le_rfl ht.1)
      (fun _ => le_rfl) tendsto_const_nhds (by simp [f.xm0,g.xm0])
    exact tendsto_nhds_unique tendsto_const_nhds lim

/-- All three-node faces other than the slow center face have a common pair of
positions almost everywhere in the initial normal label, throughout the full horizon.
Both rates and both node orientations use the physical mesh data. -/
theorem positions_unique_regular (i : Fin 3) (d : Bool) {τ T : ℝ} (rate : τ=1/2 ∨ τ=2)
    (regular : speed 3 i d ≠ 0 ∨ τ=2) (ht : 0 ≤ T)
    (f g : PathFamily 3 (rate0 3 τ) (rate1 3 τ) (cos (angle 3 i)) (speed 3 i d)) :
    ∀ᵐ z : ℝ, EqOn (f.xp z) (g.xp z) (Icc 0 T) ∧ EqOn (f.xm z) (g.xm z) (Icc 0 T) := by
  have gap (nz : speed 3 i d≠0) : |cos (angle 3 i)|/(2*3) < |speed 3 i d| := by
    obtain ⟨co,sp⟩ := n3_geometry i d
    rw [sp] at nz
    rw [co,sp]
    generalize h : threeClass i d = j at nz ⊢
    fin_cases j <;> norm_num at *
  rcases rate with h|h
  · subst τ
    have nz := regular.resolve_right (by norm_num)
    have ord : rate1 3 (1/2) ≤ rate0 3 (1/2) := by
      rw [(n3_rates _).1,(n3_rates _).2]
      obtain ⟨h1,_,_,h2,_⟩ := N3RateData.slow_bounds;linarith
    filter_upwards [volume.ae_ne (0:ℝ)] with z hz
    exact ⟨fun t hm => (positions_unique (by norm_num) ord (gap nz) f g hm.1 hz).1,
      fun t hm => (positions_unique (by norm_num) ord (gap nz) f g hm.1 hz).2⟩
  · subst τ
    have ord : rate0 3 2 ≤ rate1 3 2 := by
      rw [(n3_rates _).1,(n3_rates _).2]
      obtain ⟨_,h1,h2,_⟩ := N3RateData.fast_bounds;linarith
    by_cases nz : speed 3 i d=0
    · generalize hc : speed 3 i d=C at nz f g ⊢
      clear hc
      subst C
      filter_upwards [volume.ae_ne (0:ℝ)] with z hz
      exact zero_fast ord (neg_one_le_cos _) hz f g
    · exact fast_unique (by norm_num) ord ht (gap nz) f g

end CircleFiniteWidth.ReLUThreeRegular
