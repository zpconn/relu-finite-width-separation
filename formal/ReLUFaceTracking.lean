module
public import ReLUThreeRegular
public import ReLUResonance
import all ReLUThreeRegular
import all ReLUMixedCoefficient
import all KappaLargeGrid
import all KappaPathTrace
import all KappaPositive
import all FiniteKappaMesh
import all ThroughSelection
import Mathlib.Tactic

/-! Stability of the actual spectral side velocities at every observation time. Each
initial mark may be held fixed while the physical approximating path depends arbitrarily
on width, seed, and Clarke selection. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real CircleKink CircleKappa CircleKappaLargeGrid CircleFiniteMesh CircleThroughSelection
open CircleReLUFaceStability CircleFiniteWidth.ReLUMixedCoefficient CircleFiniteWidth.ReLUThreeRegular
open scoped Topology
namespace CircleFiniteWidth.ReLUFaceTracking

def Tracks (l r Y : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ (X : ℕ → ℝ → ℝ) (E : ℕ → ℝ), (∀ n,Window l r (X n) 0 T (E n)) →
    (∀ n,0 ≤ E n) → Tendsto E atTop (𝓝 0) → Tendsto (fun n => X n 0) atTop (𝓝 (Y 0)) →
    ∀ t∈Icc 0 T,Tendsto (fun n => X n t) atTop (𝓝 (Y t))

private theorem reg_prefix {l r : ℝ → ℝ} {z a t b : ℝ} (h : Regular l r z a b) (ht : t ≤ b) :
    Regular l r z a t := by
  have restrict' {p : ℝ → Prop} (pp : ∀ᵐ t ∂volume.restrict (Ioc a b),p t) : ∀ᵐ s ∂volume.restrict (Ioc a t),p s :=
    ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right ht)) pp
  cases h with
  | inward h => exact .inward (restrict' h)
  | throughRight h => exact .throughRight (restrict' h)
  | throughLeft h => exact .throughLeft (restrict' h)
  | repel h hn => exact .repel (restrict' h) hn

private theorem track_two {l r Y G : ℝ → ℝ} {s T : ℝ} (hs : s∈Icc 0 T) (hl : Continuous l) (hr : Continuous r)
    (y : Characteristic l r Y G) (h₁ : Regular l r (Y 0) 0 s) (h₂ : Regular l r (Y s) s T) : Tracks l r Y T := by
  intro X E x nn he hi t ht
  have part (u) (hu : u∈Icc 0 s) : Tendsto (fun n => X n u) atTop (𝓝 (Y u)) :=
    regular_convergence hu.1 hl hr (reg_prefix h₁ hu.2) (fun n => (x n).restrict le_rfl hu.1 (hu.2.trans hs.2))
      (of_characteristic y le_rfl hu.1) nn he hi
  rcases le_or_gt t s with h|h
  · exact part t ⟨ht.1,h⟩
  · exact regular_convergence h.le hl hr (reg_prefix h₂ ht.2) (fun n => (x n).restrict hs.1 h.le ht.2)
      (of_characteristic y hs.1 h.le) nn he (part s ⟨hs.1,le_rfl⟩)

private theorem track_one {l r Y G : ℝ → ℝ} {T : ℝ} (hl : Continuous l) (hr : Continuous r)
    (y : Characteristic l r Y G) (phase : Regular l r (Y 0) 0 T) : Tracks l r Y T := by
  intro X E x nn he hi t ht
  exact regular_convergence ht.1 hl hr (reg_prefix phase ht.2) (fun n => (x n).restrict le_rfl ht.1 ht.2)
    (of_characteristic y le_rfl ht.1) nn he hi

theorem Tracks.unreflect {l r Y : ℝ → ℝ} {T : ℝ}
    (h : Tracks (fun t => -r t) (fun t => -l t) (fun t => -Y t) T) : Tracks l r Y T := by
  intro X E x nn he hi t ht
  have lim := h (fun n t => -X n t) E (fun n => (x n).reflect) nn he hi.neg t ht
  simpa only [neg_neg] using lim.neg

private theorem positive_tracks {N a b c C T : ℝ} (hn : 0<N) (gap : |c|/(2*N)<C) (ht : 0 ≤ T) :
    ∃ k : ℝ, ∀ {Y G},Characteristic (leftV N a b c C) (rightV N a b c C) Y G → Y 0≠k →
      Tracks (leftV N a b c C) (rightV N a b c C) Y T := by
  have cl := cont_left N a b c C
  have cr := cont_right N a b c C
  have hp := right_positive hn gap a b
  rcases le_total b a with hba|hab
  · obtain ⟨s,hs,bef,aft⟩ := one_switch (c:=c) (C:=C) hn hba ht
    refine ⟨0,fun y nz => track_two hs cl cr y (.repel ?_ nz) (.throughRight ?_)⟩
    · exact on_interior.mono (fun t ht => ⟨bef t ht,(hp t).le⟩)
    · exact on_interior.mono (fun t ht => aft t ht)
  · obtain ⟨s,hs,bef,aft⟩ := fast_switch (c:=c) (C:=C) hn hab ht
    refine ⟨-(∫ t in (0:ℝ)..s,leftV N a b c C t),?_⟩
    intro Y G y nz
    have os : Y s≠0 := fun zz => nz (initial_threshold hs.1 cl cr bef hp (of_characteristic y le_rfl hs.1) zz)
    exact track_two hs cl cr y (.throughRight (on_interior.mono (fun t h => bef t h)))
      (.repel (on_interior.mono (fun t h => ⟨aft t h,(hp t).le⟩)) os)

private theorem negative_tracks {N a b c C T : ℝ} (hn : 0<N) (gap : |c|/(2*N)<C)
    {Y G} (y : Characteristic (fun t => -leftV N a b c C t) (fun t => -rightV N a b c C t) Y G) :
    Tracks (fun t => -leftV N a b c C t) (fun t => -rightV N a b c C t) Y T :=
  track_one (cont_left N a b c C).neg (cont_right N a b c C).neg y
    (.throughLeft (ae_of_all _ (fun t => neg_neg_of_pos (right_positive hn gap a b t))))

def PairTracks {N a b c C : ℝ} (f : PathFamily N a b c C) (T z : ℝ) : Prop :=
  Tracks (leftV N a b c C) (rightV N a b c C) (f.xp z) T ∧
  Tracks (fun t => -leftV N a b c C t) (fun t => -rightV N a b c C t) (f.xm z) T

/-- For either spectral ordering and either oriented ambient sign, almost every
fixed mark has the coupled-to-reference convergence property. -/
theorem gap_tracking {N a b c C T : ℝ} (hn : 0<N) (gap : |c|/(2*N) < |C|)
    (ht : 0 ≤ T) (f : PathFamily N a b c C) : ∀ᵐ z : ℝ, PairTracks f T z := by
  rcases le_or_gt 0 C with h|h
  · rw [abs_of_nonneg h] at gap
    obtain ⟨k,hk⟩ := positive_tracks (a:=a) (b:=b) hn gap ht
    filter_upwards [volume.ae_ne k] with z hz
    exact ⟨hk (f.pos z) (by rwa [f.xp0]),negative_tracks hn gap (f.neg z)⟩
  · rw [abs_of_neg h] at gap
    obtain ⟨k,hk⟩ := positive_tracks (a:=a) (b:=b) hn gap ht
    filter_upwards [volume.ae_ne (-k)] with z hz
    have le : leftV N a b c (-C)=fun t => -rightV N a b c C t := funext fun t => (opposite_orientation N a b c C t).1
    have re : rightV N a b c (-C)=fun t => -leftV N a b c C t := funext fun t => (opposite_orientation N a b c C t).2
    have xp : Characteristic (leftV N a b c (-C)) (rightV N a b c (-C))
        (fun t => -f.xp z t) (fun t => 1-f.gp t z) := by rw [le,re];exact reflect_characteristic (f.pos z)
    have xm : Characteristic (fun t => -leftV N a b c (-C) t) (fun t => -rightV N a b c (-C) t)
        (fun t => -f.xm z t) (fun t => 1-f.gm t z) := by simpa only [le,re,neg_neg] using! reflect_characteristic (f.neg z)
    have a1 := hk xp (by simp [f.xp0];exact fun he => hz (neg_eq_iff_eq_neg.mp he))
    have a2 := negative_tracks (T:=T) hn gap xm
    rw [le,re] at a1 a2
    exact ⟨a1.unreflect,Tracks.unreflect (by simpa only [neg_neg] using a2)⟩

theorem mixed_five_up {N : ℕ} (hn : 5 ≤ N) (odd : Odd N) (i : Fin N) (d : Bool) (τ : ℝ) {T : ℝ} (ht : 0 ≤ T)
    (f : PathFamily N (rate0 N τ) (rate1 N τ) (cos (angle N i)) (speed N i d)) : ∀ᵐ z : ℝ,PairTracks f T z :=
  gap_tracking (by exact_mod_cast (show 0<N by omega)) (speed_gap hn odd i d) ht f

theorem symmetric_tracking {N a b c T : ℝ} (_hn : 0<N)
    (sign : ∀ t∈Icc 0 T,0 ≤ selfVelocity N a b c t) (f : PathFamily N a b c 0) :
    ∀ᵐ z : ℝ,PairTracks f T z := by
  have s : ∀ᵐ t ∂volume.restrict (Ioc 0 T), leftV N a b c 0 t ≤ 0 ∧ 0 ≤ rightV N a b c 0 t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    have v := sign t ⟨ht.1.le,ht.2⟩
    simp only [leftV,rightV,zero_mul,zero_sub,zero_add]
    exact ⟨by linarith,by linarith⟩
  filter_upwards [volume.ae_ne (0:ℝ)] with z hz
  exact ⟨track_one (cont_left ..) (cont_right ..) (f.pos z) (.repel s (by rwa [f.xp0])),
    track_one (cont_left ..).neg (cont_right ..).neg (f.neg z) (.inward (s.mono fun t ht => neg_le_neg (ht.1.trans ht.2)))⟩

theorem constant_tracking {N a b T : ℝ} (hn : 0<N) (f : PathFamily N a b 0 0) :
    ∀ᵐ z : ℝ,PairTracks f T z := symmetric_tracking hn (fun t _ => by simp only [selfVelocity,zero_mul,add_zero];exact div_nonneg (exp_pos _).le hn.le) f

/-- A center face is symmetric until its single self-force zero. This covers the
whole faster branch and the slower pre-release time-weighted vector Duhamel test. -/
theorem three_center_before {a b T : ℝ} (f : PathFamily 3 a b (-1/2) 0)
    (pre : ∀ t∈Icc 0 T, decay b t ≤ 2*decay a t) : ∀ᵐ z : ℝ,PairTracks f T z :=
  symmetric_tracking (by norm_num) (fun t ht => by unfold selfVelocity;linarith [pre t ht]) f

/-- The concrete common zero is only relevant for the slower center face. -/
theorem center_pretracking {a b T : ℝ} (hab : b<a) (ht : T ≤ ReLUResonance.zeroTime a b)
    (f : PathFamily 3 a b (-1/2) 0) : ∀ᵐ z : ℝ,PairTracks f T z := by
  apply three_center_before f
  intro t hm
  have ex : exp (-(a-b)*ReLUResonance.zeroTime a b) ≤ exp (-(a-b)*t) := by
    rw [exp_le_exp];exact mul_le_mul_of_nonpos_left (hm.2.trans ht) (neg_nonpos.mpr (sub_nonneg.mpr hab.le))
  rw [ReLUResonance.root_exp hab] at ex
  have fac : decay a t=decay b t*exp (-(a-b)*t) := by unfold decay;rw [←exp_add];congr 1;ring
  rw [fac]
  nlinarith only [mul_le_mul_of_nonneg_left ex (show 0 ≤ decay b t from (exp_pos _).le)]

theorem three_regular_tracking (i : Fin 3) (d : Bool) {τ T : ℝ} (rate : τ=1/2 ∨ τ=2)
    (regular : speed 3 i d ≠ 0 ∨ τ=2) (ht : 0 ≤ T)
    (f : PathFamily 3 (rate0 3 τ) (rate1 3 τ) (cos (angle 3 i)) (speed 3 i d)) : ∀ᵐ z : ℝ,PairTracks f T z := by
  by_cases nz : speed 3 i d=0
  · have eq := regular.resolve_left (not_not_intro nz)
    subst τ
    have ord : rate0 3 2 ≤ rate1 3 2 := by rw [(n3_rates _).1,(n3_rates _).2];exact ReLUResonance.rate_orders.2.le
    generalize he : speed 3 i d=C at f nz ⊢
    clear he
    subst C
    apply symmetric_tracking (by norm_num)
    intro t hm
    have b : decay (rate1 3 2) t ≤ decay (rate0 3 2) t := by unfold decay;rw [exp_le_exp];nlinarith [mul_nonneg (sub_nonneg.mpr ord) hm.1]
    have ge := mul_le_mul_of_nonneg_right (neg_one_le_cos (angle 3 i)) (show 0 ≤ decay (rate1 3 2) t from (exp_pos _).le)
    unfold selfVelocity;linarith
  · apply gap_tracking (by norm_num) _ ht f
    obtain ⟨co,sp⟩ := n3_geometry i d
    rw [sp] at nz
    rw [co,sp]
    generalize h : threeClass i d=j at nz ⊢
    fin_cases j <;> norm_num at *

end CircleFiniteWidth.ReLUFaceTracking
