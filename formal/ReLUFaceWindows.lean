module
public import ReLUFaceRelease
public import ReLUFaceWeights
import Mathlib.Tactic

/-! Sequential stability over a finite partition of sign configurations. Every
endpoint estimate allows zero side speeds at the endpoints. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory CircleKink
open scoped Topology
namespace CircleReLUFaceStability

private theorem repel_right_convergence {l r Y : ℝ → ℝ} {X : ℕ → ℝ → ℝ} {E : ℕ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hr : Continuous r) (outward : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ r t)
    (positive : 0<Y a) (x : ∀ n,Window l r (X n) a b (E n)) (y : Window l r Y a b 0)
    (nn : ∀ n,0 ≤ E n) (he : Tendsto E atTop (𝓝 0)) (hi : Tendsto (fun n => X n a) atTop (𝓝 (Y a))) :
    Tendsto (fun n => X n b) atTop (𝓝 (Y b)) := by
  have hb : Tendsto (fun n => E n*(b-a)) atTop (𝓝 0) := by simpa using he.mul_const (b-a)
  have hm := hb.eventually_lt hi positive
  have py := positive_persists hab y le_rfl outward (by simpa using positive)
  have rr : ∀ᵐ t ∂volume.restrict (Ioc a b), |r t-r t| ≤ 0 := by simp
  have dy := right_increment hab y (hr.intervalIntegrable a b) (fun t h => py t ⟨h.1.le,h.2⟩) rr
  have yy : Y b-Y a=∫ t in a..b,r t := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using dy))
  have goal : Tendsto (fun n => |X n b-Y b|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg (X n b-Y b)) (g:=fun n => |X n a-Y a|+E n*(b-a)) ?_
    · simpa using (hi.sub_const (Y a)).abs.add hb
    · filter_upwards [hm] with n hn
      have pp := positive_persists hab (x n) (nn n) outward hn
      have h := right_increment hab (x n) (hr.intervalIntegrable a b) (fun t hh => pp t ⟨hh.1.le,hh.2⟩) rr
      rw [←yy,add_zero] at h
      have tri := abs_add_le (X n a-Y a) ((X n b-X n a)-(Y b-Y a))
      rw [show X n a-Y a+((X n b-X n a)-(Y b-Y a))=X n b-Y b by ring] at tri
      linarith
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using goal)

theorem repelling_convergence {l r Y : ℝ → ℝ} {X : ℕ → ℝ → ℝ} {E : ℕ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hl : Continuous l) (hr : Continuous r)
    (outward : ∀ᵐ t ∂volume.restrict (Ioc a b), l t ≤ 0 ∧ 0 ≤ r t) (initial : Y a ≠ 0)
    (x : ∀ n,Window l r (X n) a b (E n)) (y : Window l r Y a b 0)
    (nn : ∀ n,0 ≤ E n) (he : Tendsto E atTop (𝓝 0)) (hi : Tendsto (fun n => X n a) atTop (𝓝 (Y a))) :
    Tendsto (fun n => X n b) atTop (𝓝 (Y b)) := by
  rcases lt_or_gt_of_ne initial with h|h
  · have g := repel_right_convergence (Y:=fun t => -Y t) hab hl.neg (outward.mono fun t ht => neg_nonneg.mpr ht.1)
      (neg_pos.mpr h) (fun n => (x n).reflect) y.reflect nn he hi.neg
    simpa only [neg_neg] using g.neg
  · exact repel_right_convergence hab hr (outward.mono fun t ht => ht.2) h x y nn he hi

theorem inward_convergence {l r Y : ℝ → ℝ} {X : ℕ → ℝ → ℝ} {E : ℕ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hl : Continuous l) (hr : Continuous r)
    (inward : ∀ᵐ t ∂volume.restrict (Ioc a b), r t ≤ l t)
    (x : ∀ n,Window l r (X n) a b (E n)) (y : Window l r Y a b 0)
    (nn : ∀ n,0 ≤ E n) (he : Tendsto E atTop (𝓝 0)) (hi : Tendsto (fun n => X n a) atTop (𝓝 (Y a))) :
    Tendsto (fun n => X n b) atTop (𝓝 (Y b)) := by
  let J := fun t => max (r t-l t) 0
  have jc : Continuous J := by dsimp [J];fun_prop
  have ji : (∫ t in a..b,J t)=0 := by
    rw [intervalIntegral.integral_of_le hab]
    apply integral_eq_zero_of_ae
    exact inward.mono (fun t ht => max_eq_right (sub_nonpos.mpr ht))
  dsimp [J] at ji
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (g:=fun n => |X n a-Y a|+E n*(b-a))
  · apply Eventually.of_forall
    intro n
    have g := jump_stability hab (nn n) le_rfl (x n) y (jc.intervalIntegrable a b)
    simpa only [Real.dist_eq,ji,add_zero] using g
  · simpa using (hi.sub_const (Y a)).abs.add (he.mul_const (b-a))

/-- Complete regular windows. A weak outgoing face is stable on either side of a
nonzero label. The separate split-root theorem treats collapsed zero labels. -/
inductive Regular (l r : ℝ → ℝ) (z a b : ℝ) : Prop where
  | inward (h : ∀ᵐ t ∂volume.restrict (Ioc a b), r t ≤ l t)
  | throughRight (h : ∀ᵐ t ∂volume.restrict (Ioc a b), 0<l t)
  | throughLeft (h : ∀ᵐ t ∂volume.restrict (Ioc a b), r t<0)
  | repel (h : ∀ᵐ t ∂volume.restrict (Ioc a b), l t ≤ 0 ∧ 0 ≤ r t) (hn : z ≠ 0)

theorem regular_convergence {l r Y : ℝ → ℝ} {X : ℕ → ℝ → ℝ} {E : ℕ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hl : Continuous l) (hr : Continuous r) (phase : Regular l r (Y a) a b)
    (x : ∀ n,Window l r (X n) a b (E n)) (y : Window l r Y a b 0)
    (nn : ∀ n,0 ≤ E n) (he : Tendsto E atTop (𝓝 0)) (hi : Tendsto (fun n => X n a) atTop (𝓝 (Y a))) :
    Tendsto (fun n => X n b) atTop (𝓝 (Y b)) := by
  cases phase with
  | inward h => exact inward_convergence hab hl hr h x y nn he hi
  | throughRight h => exact through_convergence hab hl hr h x y nn he hi
  | throughLeft h => exact leftward_convergence hab hl hr h x y nn he hi
  | repel h hn => exact repelling_convergence hab hl hr h hn x y nn he hi

/-- A cut may be repeated, so this covers one, two, or three sign windows, including
the actual configurations whose velocities are sums of two exponentials. -/
theorem three_window_convergence {l r Y : ℝ → ℝ} {X : ℕ → ℝ → ℝ} {E : ℕ → ℝ} {a p q b : ℝ}
    (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b)
    (hl : Continuous l) (hr : Continuous r) (p₁ : Regular l r (Y a) a p)
    (p₂ : Regular l r (Y p) p q) (p₃ : Regular l r (Y q) q b)
    (x : ∀ n,Window l r (X n) a b (E n)) (y : Window l r Y a b 0)
    (nn : ∀ n,0 ≤ E n) (he : Tendsto E atTop (𝓝 0)) (hi : Tendsto (fun n => X n a) atTop (𝓝 (Y a))) :
    Tendsto (fun n => X n b) atTop (𝓝 (Y b)) := by
  have t₁ := regular_convergence hap hl hr p₁ (fun n => (x n).restrict le_rfl hap (hpq.trans hqb))
    (y.restrict le_rfl hap (hpq.trans hqb)) nn he hi
  have t₂ := regular_convergence hpq hl hr p₂ (fun n => (x n).restrict hap hpq hqb)
    (y.restrict hap hpq hqb) nn he t₁
  exact regular_convergence hqb hl hr p₃ (fun n => (x n).restrict (hap.trans hpq) hqb le_rfl)
    (y.restrict (hap.trans hpq) hqb le_rfl) nn he t₂

end CircleReLUFaceStability
