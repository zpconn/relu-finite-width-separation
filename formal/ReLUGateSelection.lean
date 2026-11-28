module
public import ReLUExperiment
import all CirclePathSelection
import all CircleFlowPath
import Mathlib.Tactic

/-! Borel selection of compatible per-neuron Clarke gates from a prescribed
state and velocity. The choice represents that same velocity, including at
simultaneous active faces. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter CircleFlowPath CircleStrataDynamics
open scoped Topology
namespace CircleFiniteWidth.ReLUGateSelection

/-- A closed relation with compact output space has a Borel selector on its
feasible fibers. Values off the projection are only a total extension. -/
theorem select_compact {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] (G : Set (X × Y)) (closed : IsClosed G) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (∃ y, (x,y) ∈ G) → (x,f x) ∈ G := by
  classical
  let feasible := Prod.fst '' G
  have cf : IsClosed feasible := isClosedMap_fst_of_compactSpace _ closed
  let defaultY := Classical.arbitrary Y
  let fiber (x : X) : Set Y := if x∈feasible then {y | (x,y)∈G} else {defaultY}
  have nonempty (x : X) : (fiber x).Nonempty := by
    by_cases hx : x∈feasible
    · obtain ⟨⟨u,v⟩,hg,rfl⟩ := hx
      exact ⟨v,by simpa only [fiber,ite_eq_left (show u∈feasible from ⟨(u,v),hg,rfl⟩),mem_ofPred_eq] using hg⟩
    · simp [fiber,hx]
  obtain ⟨f,mf,hf⟩ := CirclePathSelection.exists_measurable_selection fiber nonempty (fun x => by
    by_cases hx : x∈feasible
    · simpa only [fiber,ite_eq_left hx,preimage] using closed.preimage (continuous_const.prodMk continuous_id :
        Continuous (fun y : Y => (x,y)))
    · simp [fiber,hx]) (fun U hu => by
      obtain ⟨C,hC,_,hUC,_⟩ := hu.exists_iUnion_isClosed
      let piece (n : ℕ) := Prod.fst '' (G ∩ Prod.snd ⁻¹' C n)
      have hm (n) : MeasurableSet (piece n) :=
        (isClosedMap_fst_of_compactSpace _ (closed.inter ((hC n).preimage continuous_snd))).measurableSet
      have eq : {x | ∃ y∈fiber x, y∈U} = (⋃ n, piece n) ∪
          (if defaultY ∈ U then feasibleᶜ else ∅) := by
        ext x
        by_cases hx : x∈feasible
        · simp only [fiber,ite_eq_left hx,mem_ofPred_eq]
          have off : x ∉ (if defaultY∈U then feasibleᶜ else ∅) := by split <;> simp [hx]
          simp only [mem_union,off,or_false,mem_iUnion]
          constructor
          · rintro ⟨y,hg,hy⟩
            rw [←hUC] at hy
            obtain ⟨n,hn⟩ := mem_iUnion.mp hy
            exact ⟨n,(x,y),⟨hg,hn⟩,rfl⟩
          · rintro ⟨n,⟨u,y⟩,⟨hg,hy⟩,rfl⟩
            exact ⟨y,hg,hUC ▸ mem_iUnion.mpr ⟨n,hy⟩⟩
        · have no (n : ℕ) : x ∉ piece n := by rintro ⟨p,hp,rfl⟩; exact hx ⟨p,hp.1,rfl⟩
          by_cases U0 : defaultY∈U <;> simp [fiber,hx,no,U0]
      rw [eq]
      exact (MeasurableSet.iUnion hm).union (by split <;> simp [cf.measurableSet.compl]))
  refine ⟨f,mf,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := hx
  have h : x∈feasible := ⟨(x,y),hy,rfl⟩
  simpa only [fiber,ite_eq_left h,mem_ofPred_eq] using hf x

abbrev Cube (N m : ℕ) := Fin N → Fin m → unitInterval
abbrev Gate (N m : ℕ) := Fin N → Fin m → ℝ
def value {N m : ℕ} (g : Cube N m) : Gate N m := fun i j => (g i j : ℝ)

def speed {N m : ℕ} (x : Fin N → ℝ × ℝ) (y : Fin N → ℝ) (c τ : ℝ)
    (s : State m) (g : Gate N m) : State m :=
  velocity τ (fun i => row c s (x i) (g i)) (residual x y c s)

def valid {N m : ℕ} (x : Fin N → ℝ × ℝ) (y : Fin N → ℝ) (c τ : ℝ)
    (s v : State m) (g : Gate N m) : Prop :=
  (∀ i j, Admissible (pre s j (x i)) (g i j)) ∧ v=speed x y c τ s g

theorem graph_closed {N m : ℕ} (x : Fin N → ℝ × ℝ) (y : Fin N → ℝ) (c τ : ℝ) :
    IsClosed {p : (State m × State m) × Cube N m |
      valid x y c τ p.1.1 p.1.2 (value p.2)} := by
  let S := (State m × State m) × Cube N m
  have cs : Continuous (fun p : S => p.1.1) := continuous_fst.comp continuous_fst
  have cv : Continuous (fun p : S => p.1.2) := continuous_snd.comp continuous_fst
  have cg (i : Fin N) (j : Fin m) : Continuous (fun p : S => value p.2 i j) :=
    continuous_subtype_val.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  have cr (i : Fin N) : Continuous (fun p : S => residual x y c p.1.1 i) :=
    (by unfold CircleFlowPath.residual output pre; fun_prop)
  have rowc (i : Fin N) (d : Coord m) : Continuous (fun p : S => row c p.1.1 (x i) (value p.2 i) d) := by
    obtain ⟨j,k⟩ := d
    fin_cases k <;> simp [row,pre] <;> fun_prop
  have vc : Continuous (fun p : S => speed x y c τ p.1.1 (value p.2)) := by
    apply continuous_pi
    intro d
    unfold speed velocity CircleFlowPath.gradient
    fun_prop
  apply IsClosed.inter _ (isClosed_eq cv vc)
  change IsClosed {p : S | ∀ i j, Admissible (pre p.1.1 j (x i)) (value p.2 i j)}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter; intro i
  apply isClosed_iInter; intro j
  let s := fun p : S => pre p.1.1 j (x i)
  let g := fun p : S => value p.2 i j
  have ms : Continuous s := by dsimp [s,pre]; fun_prop
  have same : {p : S | Admissible (s p) (g p)} =
    ({p | s p ≤ 0} ∪ {p | g p = 1}) ∩ ({p | 0 ≤ s p} ∪ {p | g p = 0}) := by
    ext p
    simp only [Admissible,mem_ofPred_eq,mem_inter_iff,mem_union]
    have b := (p.2 i j).property
    change 0≤g p ∧ g p≤1 at b
    constructor
    · intro h
      exact ⟨by by_cases u : s p ≤ 0; exact Or.inl u; exact Or.inr (h.2.2.1 (lt_of_not_ge u)),
        by by_cases u : 0 ≤ s p; exact Or.inl u; exact Or.inr (h.2.2.2 (lt_of_not_ge u))⟩
    · intro h
      exact ⟨b.1,b.2,fun hp => h.1.resolve_left hp.not_ge, fun hp => h.2.resolve_left hp.not_ge⟩
  rw [same]
  exact ((isClosed_le ms continuous_const).union (isClosed_eq (cg i j) continuous_const)).inter
    ((isClosed_le continuous_const ms).union (isClosed_eq (cg i j) continuous_const))

theorem state_selector {N m : ℕ} (x : Fin N → ℝ × ℝ) (y : Fin N → ℝ) (c τ : ℝ) :
    ∃ f : State m × State m → Gate N m, Measurable f ∧
      ∀ s v, (∃ g, valid x y c τ s v g) → valid x y c τ s v (f (s,v)) := by
  let G := {p : (State m × State m) × Cube N m | valid x y c τ p.1.1 p.1.2 (value p.2)}
  obtain ⟨f,mf,hf⟩ := select_compact G (graph_closed x y c τ)
  refine ⟨fun sv => value (f sv),?_,fun s v hx => hf (s,v) ?_⟩
  · exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
      measurable_subtype_coe.comp ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp mf))
  · obtain ⟨g,hg⟩ := hx
    exact ⟨fun i j => ⟨g i j,(hg.1 i j).1,(hg.1 i j).2.1⟩,hg⟩

open ReLUExperiment

def extended {L : ℕ} (Z : Trajectories L) (q : Bool) (z : Sample L) (t : ℝ) :=
  Z q z (max t 0)

theorem extended_continuous {N L : ℕ} {Z : Trajectories L} {y : Fin N → ℝ}
    (P : Physical y Z) (q : Bool) (z : Sample L) : Continuous (extended Z q z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let T := max t 0+1
  have ht : 0≤T := by dsimp [T]; linarith [le_max_right t 0]
  have hm : max t 0<T := by dsimp [T]; linarith
  have on : ContinuousOn (Z q z) (Icc 0 T) :=
    continuousOn_pi.mpr fun p => by simpa only [uIcc_of_le ht] using ((P.flow q z T ht).ac p).continuousOn
  have clip : Continuous (fun u : ℝ => min (max u 0) T) := (continuous_id.max continuous_const).min continuous_const
  have agree := on.comp_continuous clip (fun u => ⟨le_min (le_max_right ..) ht,min_le_right ..⟩)
  apply agree.continuousAt.congr_of_eventuallyEq
  filter_upwards [(continuous_id.max continuous_const).continuousAt.eventually_lt continuousAt_const hm] with u hu
  change max u 0<T at hu
  simp only [extended,Function.comp_apply,min_eq_left hu.le]

theorem extended_measurable {N L : ℕ} {Z : Trajectories L} {y : Fin N → ℝ} (P : Physical y Z) (q : Bool) :
    Measurable (fun p : Sample L × ℝ => extended Z q p.1 p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u:=fun t z => extended Z q z t)
    (extended_continuous P q) (fun t => P.measurable_state q _ (le_max_right t 0))
  exact h.comp measurable_swap

def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def velocitySample {L : ℕ} (Z : Trajectories L) (q : Bool) (p : Sample L × ℝ) : State (L+L) :=
  fun k => limUnder atTop (fun n : ℕ => (step n)⁻¹ *
    (extended Z q p.1 (p.2+step n) k - extended Z q p.1 p.2 k))

theorem velocitySample_measurable {N L : ℕ} {Z : Trajectories L} {y : Fin N → ℝ}
    (P : Physical y Z) (q : Bool) : Measurable (velocitySample Z q) := by
  have h := extended_measurable P q
  refine Measurable.of_eval fun k => StronglyMeasurable.measurable (StronglyMeasurable.limUnder ?_)
  intro n
  have hshift := h.comp (measurable_fst.prodMk (measurable_snd.add_const (step n)))
  exact (((measurable_pi_apply k).comp hshift).sub ((measurable_pi_apply k).comp h)
    |>.const_mul (step n)⁻¹).stronglyMeasurable

theorem velocitySample_eq {L : ℕ} {Z : Trajectories L} {q : Bool} {z : Sample L} {t : ℝ} (ht : 0<t)
    {v : State (L+L)} (hd : ∀ p, HasDerivAt (fun u => Z q z u p) (v p) t) :
    velocitySample Z q (z,t)=v := by
  funext k
  have h : (fun u => extended Z q z u k) =ᶠ[𝓝 t] (fun u => Z q z u k) :=
    (eventually_gt_nhds ht).mono fun u hu => by simp [extended,max_eq_left hu.le]
  have diff := h.hasDerivAt_iff.mpr (hd k)
  have hs : Tendsto step atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by change 0<1/((n:ℝ)+1); positivity⟩
  exact (diff.tendsto_slope_zero_right.comp hs).limUnder_eq

/-- A common Borel representative of every neuron gate in seed and time.
At positive times it produces the actual derivative almost everywhere along
each chosen physical trajectory. -/
theorem physical_gates {N L : ℕ} {Z : Trajectories L} {y : Fin N → ℝ} (P : Physical y Z) (q : Bool) :
    ∃ g : Sample L × ℝ → Gate N (L+L), Measurable g ∧
      ∀ z, ∀ᵐ t : ℝ, 0<t → valid (circleInput N) y (widthScale (L+L)) (SmoothBias.rate q)
        (Z q z t) (curveVelocity (Z q z) t) (g (z,t)) := by
  obtain ⟨f,mf,hf⟩ := state_selector (m:=L+L) (circleInput N) y (widthScale (L+L)) (SmoothBias.rate q)
  let pair := fun p : Sample L × ℝ => (extended Z q p.1 p.2, velocitySample Z q p)
  refine ⟨f ∘ pair,mf.comp ((extended_measurable P q).prodMk (velocitySample_measurable P q)),?_⟩
  intro z
  have all := ae_all_iff.mpr (fun n : ℕ => (P.flow q z (n:ℝ) (Nat.cast_nonneg n)).compatible)
  filter_upwards [all] with t h
  intro ht
  obtain ⟨n,hn⟩ := exists_nat_ge t
  obtain ⟨g,adm,der⟩ := h n (by rw [uIcc_of_le (Nat.cast_nonneg n)]; exact ⟨ht.le,hn⟩)
  have d : curveVelocity (Z q z) t = speed (circleInput N) y (widthScale (L+L)) (SmoothBias.rate q) (Z q z t) g :=
    funext fun k => (der k).deriv
  have same := velocitySample_eq ht der
  have st : extended Z q z t = Z q z t := by simp [extended,max_eq_left ht.le]
  change valid _ _ _ _ _ _ (f (extended Z q z t,velocitySample Z q (z,t)))
  have sv : velocitySample Z q (z,t)=curveVelocity (Z q z) t := same.trans d.symm
  rw [st,sv]
  exact hf _ _ ⟨g,adm,d⟩

end CircleFiniteWidth.ReLUGateSelection
