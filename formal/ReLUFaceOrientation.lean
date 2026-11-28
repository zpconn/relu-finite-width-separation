module
public import ReLUFaceContraction
public import FiniteKappaMesh
public import FaceGeometry
import all FaceGeometry
import all CircleTangentDrift
import all CircleFlowPath
import all CircleEscapeBridge
import all StrataDynamics
import Mathlib.Tactic

/-! Finite physical grid masks on a single training face. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Finset CircleFlowPath CircleFiniteMesh
open CircleFiniteWidth.ReLUFacePrimitive
namespace CircleFiniteWidth.ReLUFaceOrientation

def sign (d : Bool) : ℝ := if d then 1 else -1
def tangentGate {N : ℕ} (i : Fin N) (d : Bool) (j : Fin N) := CircleTangentDrift.actualGate
  (sign d*sin (angle N j-angle N i))

private theorem angle_add {N : ℕ} [NeZero N] (f : ℝ→ℝ) (per : Function.Periodic f (2*π)) (i j : Fin N) :
    f (angle N ((j+i):Fin N)-angle N i)=f (angle N j) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  by_cases h : (j:ℕ)+(i:ℕ)<N
  · rw [angle,Fin.val_add,Nat.mod_eq_of_lt h,Nat.cast_add]
    congr 1;unfold angle;ring
  · have he : ((j:ℕ)+(i:ℕ))%N=(j:ℕ)+(i:ℕ)-N := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [angle,Fin.val_add,he,Nat.cast_sub (by omega),Nat.cast_add]
    rw [show 2*π/N*((j:ℝ)+(i:ℝ)-N)-angle N i=angle N j-2*π by unfold angle;field_simp;ring]
    exact per.sub_eq _

private theorem neg_angle {N : ℕ} [NeZero N] (f : ℝ→ℝ) (per : Function.Periodic f (2*π)) (j : Fin N) :
    f (-angle N ((-j):Fin N))=f (angle N j) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  by_cases hz : j=0
  · simp [hz,angle]
  · have hj : 0<j.val := Nat.pos_of_ne_zero (fun h => hz (Fin.ext (by simpa using h)))
    rw [angle,Fin.neg_def]
    change f (-(2*π/N*((((N-j.val)%N:ℕ):ℝ))))=_
    rw [Nat.mod_eq_of_lt (by omega),Nat.cast_sub j.isLt.le]
    rw [show -(2*π/N*(N-(j:ℝ)))=angle N j-2*π by unfold angle;field_simp;ring]
    exact per.sub_eq _

private theorem rotate_sum {N : ℕ} [NeZero N] (f : ℝ→ℝ) (per : Function.Periodic f (2*π))
    (i : Fin N) (d : Bool) :
    (∑ j : Fin N, f (sign d*(angle N j-angle N i)))=∑ j : Fin N, f (angle N j) := by
  have pp : Function.Periodic (fun t => f (sign d*t)) (2*π) := by
    cases d
    · intro t;simp only [sign,Bool.false_eq_true,↓reduceIte,neg_one_mul,neg_add_rev]
      convert per.sub_eq (-t) using 2;ring
    · simpa [sign] using per
  rw [←Equiv.sum_comp (Equiv.addRight i) (fun j : Fin N => f (sign d*(angle N j-angle N i)))]
  change (∑ j : Fin N, f (sign d*(angle N ((j+i):Fin N)-angle N i)))=_
  simp_rw [show ∀ j : Fin N, f (sign d*(angle N ((j+i):Fin N)-angle N i))=f (sign d*angle N j) from
    fun j => angle_add (fun t => f (sign d*t)) pp i j]
  cases d
  · simp only [sign,Bool.false_eq_true,↓reduceIte,neg_one_mul]
    rw [←Equiv.sum_comp (Equiv.neg (Fin N)) (fun j : Fin N => f (-angle N j))]
    exact Finset.sum_congr rfl (fun j _ => neg_angle f per j)
  · simp [sign]

private theorem half_reindex {k : ℕ} (hk : 0<k) (f : ℝ→ℝ) :
    let N := 2*k+1
    let h := π/N
    (∑ j : Fin N, if 0<sin (angle N j) then f (angle N j) else 0)=
      ∑ l∈range k, f (CircleFaceGeometry.offset h l) := by
  intro N h
  have n : (N:ℝ)=2*(k:ℝ)+1 := by dsimp [N];push_cast;rfl
  have np : 0<(N:ℝ) := by positivity
  rw [Fin.sum_univ_eq_sum_range (fun j => if 0<sin (angle N j) then f (angle N j) else 0)]
  have eq : N=(k+1)+k := by dsimp [N];omega
  let v := fun j => if 0<sin (angle N j) then f (angle N j) else 0
  change (∑ j∈range N, v j)=_
  have ex : (∑ j∈range N, v j)=(∑ j∈range k, v (j+1))+v 0+∑ j∈range k,v (k+1+j) := by rw [eq,Finset.sum_range_add,Finset.sum_range_succ' v]
  rw [ex]
  have first (j : ℕ) (hj : j∈range k) :
      (if 0<sin (angle N (j+1)) then f (angle N (j+1)) else 0) = f (CircleFaceGeometry.offset h j) := by
    have pos : 0<angle N (j+1) := by unfold angle;positivity
    have lt : angle N (j+1)<π := by
      have jn : 2*((j:ℝ)+1)<(N:ℝ) := by rw [n];exact_mod_cast (by have := mem_range.mp hj;omega : 2*(j+1)<2*k+1)
      unfold angle
      rw [div_mul_eq_mul_div,div_lt_iff₀ np,Nat.cast_add,Nat.cast_one]
      nlinarith only [mul_pos (sub_pos.mpr jn) pi_pos]
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h (sin_pos_of_pos_of_lt_pi pos lt)))]
    congr 1;dsimp [CircleFaceGeometry.offset,h,angle];push_cast;ring
  have last (j : ℕ) (hj : j∈range k) :
      (if 0<sin (angle N (k+1+j)) then f (angle N (k+1+j)) else 0)=0 := by
    have l : N≤2*(k+1+j) := by dsimp [N];omega
    have u : k+1+j≤N := by dsimp [N];have := mem_range.mp hj;omega
    have l' : π≤angle N (k+1+j) := by
      have q : (N:ℝ)≤2*(k+1+j:ℕ) := by exact_mod_cast l
      unfold angle;rw [div_mul_eq_mul_div,le_div_iff₀ np]
      nlinarith only [mul_nonneg (sub_nonneg.mpr q) pi_pos.le]
    have u' : angle N (k+1+j)≤2*π := by
      have q : ((k+1+j:ℕ):ℝ)≤N := by exact_mod_cast u
      unfold angle;rw [div_mul_eq_mul_div,div_le_iff₀ np]
      nlinarith only [mul_nonneg (sub_nonneg.mpr q) pi_pos.le]
    have z := sin_nonpos_of_nonpos_of_neg_pi_le (x:=angle N (k+1+j)-2*π) (by linarith) (by linarith)
    rw [sin_sub_two_pi] at z
    simp [not_lt.mpr z]
  change (∑ j∈range k,v (j+1))+v 0+(∑ j∈range k,v (k+1+j))=_
  rw [show (∑ j∈range k,v (j+1))=_ from Finset.sum_congr rfl first,show (∑ j∈range k,v (k+1+j))=0 from Finset.sum_eq_zero last]
  simp [v,angle]

/-- The oriented physical angular sum is exactly the positive half-mesh, at
every marked node and for both orientations. -/
theorem physical_half {N : ℕ} (hN : 3≤N) (odd : Odd N) (i : Fin N) (d : Bool)
    (A B : ℝ) :
    (∑ j∈Finset.univ.erase i, (A+B*cos (angle N j))*tangentGate i d j*cos (angle N j-angle N i)) =
      ∑ l∈range (N/2), (A+B*cos (angle N i+sign d*CircleFaceGeometry.offset (π/N) l))*
        cos (CircleFaceGeometry.offset (π/N) l) := by
  obtain ⟨k,hk⟩ := odd
  have hkn : 0<k := by omega
  have hkN : N=2*k+1 := by omega
  subst N
  let N := 2*k+1
  let a := angle N i
  let f := fun t => if 0<sin t then (A+B*cos (a+sign d*t))*cos t else 0
  have per : Function.Periodic f (2*π) := by
    intro t
    dsimp only [f]
    rw [sin_add_two_pi,cos_add_two_pi]
    cases d
    · simp only [sign,Bool.false_eq_true,↓reduceIte,neg_one_mul]
      rw [show a+ -(t+2*π)=(a+ -t)-2*π by ring,cos_sub_two_pi]
    · simp only [sign,↓reduceIte,one_mul,←add_assoc,cos_add_two_pi]
  have term (j : Fin N) : (A+B*cos (angle N j))*tangentGate i d j*cos (angle N j-angle N i) =
      f (sign d*(angle N j-angle N i)) := by
    dsimp [f,tangentGate,CircleTangentDrift.actualGate,a]
    cases d <;> simp only [sign,Bool.false_eq_true,↓reduceIte,neg_one_mul,one_mul,neg_neg,sin_neg,cos_neg,
      add_sub_cancel] <;> split <;> simp_all
  have erase : (∑ j∈Finset.univ.erase i, f (sign d*(angle N j-angle N i)))=
     ∑ j : Fin N, f (sign d*(angle N j-angle N i)) := by
    have u := Finset.sum_erase_add (Finset.univ) (fun j : Fin N => f (sign d*(angle N j-angle N i))) (Finset.mem_univ i)
    rw [show f (sign d*(angle N i-angle N i))=0 by simp [f],add_zero] at u
    exact u
  calc
    _ = ∑ j∈Finset.univ.erase i, f (sign d*(angle N j-angle N i)) := Finset.sum_congr rfl (fun j _ => term j)
    _ = ∑ j : Fin N, f (angle N j) := erase.trans (rotate_sum f per i d)
    _ = ∑ l∈range k, (A+B*cos (a+sign d*CircleFaceGeometry.offset (π/N) l))*cos (CircleFaceGeometry.offset (π/N) l) := half_reindex hkn (fun t => (A+B*cos (a+sign d*t))*cos t)
    _ = _ := by rw [show (2*k+1)/2=k by omega]

theorem node_dot {N : ℕ} (i j : Fin N) :
    CircleStrataDynamics.dot (circleInput N j) (circleInput N i)=cos (angle N j-angle N i) := by
  change cos (angle N j)*cos (angle N i)+sin (angle N j)*sin (angle N i)=_
  rw [cos_sub]

/-- Actual initial tangent coordinate, signed counterclockwise. -/
def transverse {m N : ℕ} (z : State m) (j : Fin m) (i : Fin N) :=
  -sin (angle N i)*z (j,1)+cos (angle N i)*z (j,2)

theorem split_projection {m N : ℕ} (z : State m) (j : Fin m) (i l : Fin N) :
    pre z j (circleInput N l)=pre z j (circleInput N i)*cos (angle N l-angle N i)+
      transverse z j i*sin (angle N l-angle N i) := by
  change cos (angle N l)*z (j,1)+sin (angle N l)*z (j,2)=
    (cos (angle N i)*z (j,1)+sin (angle N i)*z (j,2))*_+_*_
  rw [cos_sub,sin_sub,transverse]
  linear_combination -(cos (angle N l)*z (j,1)+sin (angle N l)*z (j,2))*(sin_sq_add_cos_sq (angle N i))

/-- Exclusion of a second tube forces every other initial gate to equal its
exact tangent sign, even though the normal coordinate need only be small. -/
theorem actual_orientation {m N : ℕ} (z : State m) (j : Fin m) (i : Fin N) (β : ℝ)
    (mark : |pre z j (circleInput N i)|≤β)
    (off : ∀ l, l≠i → β < |pre z j (circleInput N l)|) :
    ∀ l, l≠i → CircleTangentDrift.actualGate (pre z j (circleInput N l))=
      tangentGate i (decide (0<transverse z j i)) l := by
  intro l hl
  have H := split_projection z j i l
  let c := cos (angle N l-angle N i)
  let s := sin (angle N l-angle N i)
  let t := transverse z j i
  let a := pre z j (circleInput N i)
  let b := pre z j (circleInput N l)
  have B : |a*c|≤β := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans mark
  have excl : β < |b| := off l hl
  have eq : b=a*c+t*s := H
  have cmp : (0<b ↔ 0<t*s) := by
    by_cases bh : 0<b
    · rw [abs_of_pos bh] at excl
      exact iff_of_true bh (by linarith [le_abs_self (a*c)])
    · rw [abs_of_nonpos (le_of_not_gt bh)] at excl
      exact iff_of_false bh (by linarith [neg_le_abs (a*c)])
  have nt : t≠0 := by
    intro e;rw [e,zero_mul,add_zero] at eq;rw [eq] at excl;linarith
  change CircleTangentDrift.actualGate b=CircleTangentDrift.actualGate (sign (decide (0<t))*s)
  by_cases hp : 0<t
  · simp only [CircleTangentDrift.actualGate,sign,decide_eq_true hp,↓reduceIte,one_mul,cmp,mul_pos_iff_of_pos_left hp]
  · have hn : t<0 := lt_of_le_of_ne (le_of_not_gt hp) nt
    have flip : (0<t*s ↔ s<0) := by rw [mul_pos_iff];simp [hn,hp]
    simp only [CircleTangentDrift.actualGate,sign,decide_eq_false hp,Bool.false_eq_true,↓reduceIte,neg_one_mul,cmp,flip,neg_pos]

theorem half_cosine {N : ℕ} (hN : 3≤N) (ho : Odd N) (i : Fin N) (d : Bool) :
    (∑ l∈Finset.univ.erase i, tangentGate i d l*CircleStrataDynamics.dot (circleInput N l) (circleInput N i)) =
      -(1/2:ℝ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  obtain ⟨k,hk⟩ := ho
  have n : (N:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast (by omega : N=2*k+1)
  have small : π/N<π/2 := by rw [div_lt_div_iff₀ hn (by norm_num)];nlinarith only [mul_pos (sub_pos.mpr (show (2:ℝ)<N by exact_mod_cast (by omega : 2<N))) pi_pos]
  have h := (CircleFaceGeometry.half_sums (k:=k) (h:=π/N) (by positivity) small (by rw [←n];field_simp)).1
  have ph := physical_half hN ⟨k,hk⟩ i d 1 0
  simp only [zero_mul,add_zero,one_mul] at ph
  simp_rw [node_dot]
  rw [ph,show N/2=k by omega,h];ring

/-- On the physical single-tube sector the two-mode force is exactly the
published oriented coefficient; r is prediction minus target. -/
theorem mixed_velocity {N : ℕ} (hN : 3≤N) (ho : Odd N) (i : Fin N) (d : Bool) (A B : ℝ) :
    let r := fun l : Fin N => -(A+B*cos (angle N l))
    ambient (circleInput N) i (tangentGate i d) r+(-r i/N)/2=B*speed N i d := by
  intro r
  obtain ⟨k,hk⟩ := ho
  have n : (N:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast (by omega : N=2*k+1)
  have n2 : (2:ℝ)<N := by exact_mod_cast (by omega : 2<N)
  have hn : (0:ℝ)<N := by linarith
  have small : π/N<π/2 := by rw [div_lt_div_iff₀ hn (by norm_num)];nlinarith only [mul_pos (sub_pos.mpr n2) pi_pos]
  have h := CircleFaceGeometry.ambient_eq (k:=k) (h:=π/N) (by positivity) small
    (by rw [←n];field_simp) (angle N i) A B d
  have ph := physical_half hN ⟨k,hk⟩ i d A B
  rw [show N/2=k by omega] at ph
  simp only [ambient,r,neg_mul,Finset.sum_neg_distrib,mul_neg,neg_neg,node_dot]
  simp only [←mul_assoc] at ph ⊢
  rw [ph]
  unfold CircleFaceGeometry.ambient at h
  rw [←n] at h
  dsimp only [speed,sign] at *
  linear_combination h

end CircleFiniteWidth.ReLUFaceOrientation
