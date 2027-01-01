/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Patches
public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Directed

/-!
# Reading a triangular map from a tiling

A mark is the corner between an incoming and an outgoing edge. Each triangle has
exactly one mark. Connectivity across edges is expressed by propagating a value
constant on each triangle and unchanged by reversing a dart.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch

open SimpleGraph.UpwardFaces Finset

variable {V : Type} {F G : V → V → V → Prop} {D : V → V → Prop} {x y z : V}

/-- A marked dart starts at the middle vertex of the triangle on its left. -/
def Mid (F : V → V → V → Prop) (D : V → V → Prop) (x y : V) :=
  ∃ z, F x y z ∧ ¬ (D x y ↔ D x z)

/-- A loopless, cyclically closed triangle relation with unique left faces, exactly one
marked corner per face, and connectivity across edges. Boundary darts may be unpaired. -/
structure Chart (F : V → V → V → Prop) (D : V → V → Prop) : Prop where
  rot : ∀ ⦃x y z⦄, F x y z → F y z x
  ne : ∀ ⦃x y z⦄, F x y z → x ≠ y
  unique : ∀ ⦃x y z w⦄, F x y z → F x y w → z = w
  one : ∀ ⦃x y z⦄, F x y z →
    (Mid F D x y ∧ ¬Mid F D y z ∧ ¬Mid F D z x) ∨
    (Mid F D y z ∧ ¬Mid F D z x ∧ ¬Mid F D x y) ∨
    (Mid F D z x ∧ ¬Mid F D x y ∧ ¬Mid F D y z)
  dual : ∀ q : V → V → Prop, (∀ i j, Edge F i j → (q i j ↔ q j i)) →
    (∀ i j k, F i j k → (q i j ↔ q j k)) →
    ∀ ⦃i j k l⦄, Edge F i j → Edge F k l → (q i j ↔ q k l)

private theorem mid_or : Mid (fun i j k => F i j k ∨ G i j k) D x y ↔
    Mid F D x y ∨ Mid G D x y := by simp only [Mid, or_and_right, exists_or]

private theorem mid_left (dis : ∀ i j, Edge F i j → ¬ Edge G i j) (e : Edge F x y) :
    Mid (fun i j k => F i j k ∨ G i j k) D x y ↔ Mid F D x y := by
  rw [mid_or, or_iff_left]
  exact fun ⟨k, h, _⟩ => dis _ _ e ⟨k, h⟩

private theorem edge_or : Edge (fun i j k => F i j k ∨ G i j k) x y ↔ Edge F x y ∨ Edge G x y :=
  exists_or

private theorem merge (a : Chart F D) (b : Chart G D)
    (dis : ∀ i j, Edge F i j → ¬ Edge G i j) (e : Edge F x y) (g : Edge G y x) :
    Chart (fun i j k => F i j k ∨ G i j k) D := by
  refine ⟨fun i j k h => h.imp (a.rot ·) (b.rot ·), fun i j k h => h.elim (a.ne ·) (b.ne ·),
    ?_, ?_, ?_⟩
  · rintro i j k l (f | f) (h | h)
    · exact a.unique f h
    · exact (dis i j ⟨_, f⟩ ⟨_, h⟩).elim
    · exact (dis i j ⟨_, h⟩ ⟨_, f⟩).elim
    · exact b.unique f h
  · rintro i j k (f | f)
    · rw [mid_left dis ⟨_, f⟩, mid_left dis ⟨_, a.rot f⟩, mid_left dis ⟨_, a.rot (a.rot f)⟩]
      exact a.one f
    · have only {i j} (m : Edge G i j) :
          Mid (fun x y z => F x y z ∨ G x y z) D i j ↔ Mid G D i j := by
        rw [mid_or, or_iff_right]
        exact fun ⟨_, h, _⟩ => dis _ _ ⟨_, h⟩ m
      rw [only ⟨_, f⟩, only ⟨_, b.rot f⟩, only ⟨_, b.rot (b.rot f)⟩]
      exact b.one f
  · intro q s t i j k l h f
    have same {u v} (a' : Edge (fun x y z => F x y z ∨ G x y z) u v) : q u v ↔ q x y := by
      rcases edge_or.mp a' with m | m
      · exact a.dual q (fun _ _ n => s _ _ (edge_or.mpr (.inl n)))
          (fun _ _ _ n => t _ _ _ (.inl n)) m e
      · exact (b.dual q (fun _ _ n => s _ _ (edge_or.mpr (.inr n)))
          (fun _ _ _ n => t _ _ _ (.inr n)) m g).trans (s y x (edge_or.mpr (.inr g)))
    exact (same h).trans (same f).symm

private theorem single {i j k : V} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : ¬(D j i ↔ D j k)) (b : D i j ↔ D i k) (c : D k i ↔ D k j) :
    Chart (Cyc i j k) D ∧ ∀ x y, Mid (Cyc i j k) D x y ↔ x = j ∧ y = k := by
  have eq (x y) : Mid (Cyc i j k) D x y ↔ x = j ∧ y = k := by
    simp only [Mid, Cyc, or_and_right, exists_or]
    grind only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, eq⟩
  · grind only [Cyc]
  · grind only [Cyc]
  · grind only [Cyc]
  · simp only [eq]; grind only [Cyc]
  · intro q _ t x y u v h g
    have ab := t i j k (.inl ⟨rfl, rfl, rfl⟩)
    have bc := t j k i (.inr (.inl ⟨rfl, rfl, rfl⟩))
    obtain ⟨_, h⟩ := h
    obtain ⟨_, g⟩ := g
    grind only [Cyc]

open Classical in
/-- The number of marked corners at one vertex. -/
noncomputable def load [Fintype V] (F : V → V → V → Prop) (D : V → V → Prop) (x : V) :=
  ∑ y, if Mid F D x y then 1 else (0 : ℕ)

variable [Fintype V]

private theorem load_merge (x : V) (dis : ∀ i j, Edge F i j → ¬ Edge G i j) :
    load (fun i j k => F i j k ∨ G i j k) D x = load F D x + load G D x := by
  classical
  unfold load
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have no : Mid F D x y → ¬ Mid G D x y :=
    fun ⟨_, h, _⟩ ⟨_, g, _⟩ => dis x y ⟨_, h⟩ ⟨_, g⟩
  simp only [mid_or]
  split_ifs <;> grind

private def Labels (p : Record) (l : V → Site) (D : V → V → Prop) :=
  ∀ ⦃u v b⦄, (u, v, b) ∈ p.1 → ∃ i j, l i = u ∧ l j = v ∧ (D i j ↔ b = true) ∧
    (D j i ↔ b = false)

private theorem read_map {l : V → Site} (inj : Function.Injective l) {p : Record}
    (h : Joined p) (s : (darts p).Nodup) (a : Labels p l D) :
    ∃ F, Chart F D ∧ (∀ i j, Edge F i j ↔ ∃ b, (l i, l j, b) ∈ p.1) ∧
      ∀ i, load F D i = p.2.count (l i) := by
  classical
  induction h with
  | tri u v w b =>
    obtain ⟨i, j, rfl, rfl, h₁, h₂⟩ := a (u := u) (v := v) (b := b) (by simp [side])
    obtain ⟨j', k, e, rfl, g₁, g₂⟩ := a (u := l j) (v := w) (b := b) (by simp [side])
    have := inj e
    subst j'
    obtain ⟨k', i', d, f, n₁, n₂⟩ := a (u := l k) (v := l i) (b := !b) (by simp [side])
    have := inj d
    have := inj f
    subst k' i'
    obtain ⟨c, eq⟩ := single (D := D) (i := i) (j := j) (k := k)
      (by cases b <;> grind) (by cases b <;> grind) (by cases b <;> grind)
      (by cases b <;> grind) (by cases b <;> grind) (by cases b <;> grind)
    refine ⟨_, c, fun x y => ?_, fun x => ?_⟩
    · simp [Edge, Cyc, side, mark, inj.eq_iff, exists_or]
    · by_cases h : x = j <;> simp [load, eq, side, mark, inj.eq_iff, h]
  | @add p q u v b _ _ e g ih jh =>
    rw [darts, Prod.fst_add, Multiset.map_add, Multiset.nodup_add] at s
    have left : Labels p l D := fun _ _ _ m => a (Multiset.mem_add.mpr (.inl m))
    have right : Labels q l D := fun _ _ _ m => a (Multiset.mem_add.mpr (.inr m))
    obtain ⟨F, hf, ef, wf⟩ := ih s.1 left
    obtain ⟨G, hg, eg, wg⟩ := jh s.2.1 right
    obtain ⟨i, j, rfl, rfl, _⟩ := left e
    have dis (x y : V) (f : Edge F x y) (t : Edge G x y) : False := by
      obtain ⟨_, m⟩ := (ef x y).mp f
      obtain ⟨_, k⟩ := (eg x y).mp t
      exact Multiset.disjoint_left.mp s.2.2 (Multiset.mem_map.mpr ⟨_, m, rfl⟩)
        (Multiset.mem_map.mpr ⟨_, k, rfl⟩)
    refine ⟨_, merge hf hg dis ((ef i j).mpr ⟨_, e⟩) ((eg j i).mpr ⟨_, g⟩),
      fun x y => ?_, fun x => ?_⟩
    · simp only [edge_or, ef, eg, Prod.fst_add, Multiset.mem_add, exists_or]
    · rw [load_merge x dis, wf, wg, Prod.snd_add, Multiset.count_add]

open Classical in
/-- A triangular chart on its active vertices, with paired incidences, an orientation,
and two marks at each vertex except the endpoints of a distinguished edge. -/
structure Cover (F : V → V → V → Prop) (D : V → V → Prop) (a c : V) : Prop
    extends Chart F D where
  active : ∀ x, ∃ y, Edge F x y
  rev : ∀ ⦃x y⦄, Edge F x y → Edge F y x
  dir : ∀ ⦃x y⦄, Edge F x y → (D y x ↔ ¬D x y)
  outer : Edge F a c
  count : ∀ x, load F D x = if x = a ∨ x = c then 0 else 2

private theorem unique_flag {p : Record} (s : (darts p).Nodup) {u v : Site} {i j : Bool}
    (h : (u, v, i) ∈ p.1) (k : (u, v, j) ∈ p.1) : i = j := by
  obtain ⟨l, e⟩ := Quot.exists_rep p.1
  change (l : Multiset (Site × Site × Bool)) = p.1 at e
  rw [darts, ← e, Multiset.map_coe, Multiset.coe_nodup] at s
  rw [← e, Multiset.mem_coe] at h k
  exact (Prod.mk.inj (Prod.mk.inj (List.inj_on_of_nodup_map s h k rfl)).2).2

/-- If a joined record is closed at `a,c` and contains the forward dart from `a` to `c`,
some finite cover with injective site labels represents every forward dart of the record
by a directed edge. -/
theorem realize {p : Record} {a c : Site} (h : Joined p) (s : Closed a c p)
    (ac : (a, c, true) ∈ p.1) : ∃ (n : ℕ) (l : Fin n → Site) (F : Fin n → Fin n → Fin n → Prop)
      (D : Fin n → Fin n → Prop) (x y : Fin n), Function.Injective l ∧ Cover F D x y ∧
      ∀ u v, (u, v, true) ∈ p.1 → ∃ i j, l i = u ∧ l j = v ∧ Edge F i j ∧ D i j := by
  classical
  let t := (p.1.map Prod.fst).toFinset
  let e := (Fintype.equivFin (↥t)).symm
  let l (i : Fin (Fintype.card (↥t))) := (e i).val
  have inj : Function.Injective l := Subtype.val_injective.comp e.injective
  have defn (u : Site) : (∃ i, l i = u) ↔ ∃ v b, (u, v, b) ∈ p.1 := by
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨⟨x, y, b⟩, m, eq⟩ := Multiset.mem_map.mp
        (Multiset.mem_toFinset.mp (show l i ∈ t from (e i).property))
      exact ⟨y, b, by rw [← eq]; exact m⟩
    · rintro ⟨v, b, m⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨u, Multiset.mem_toFinset.mpr
        (Multiset.mem_map.mpr ⟨_, m, rfl⟩)⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  let D i j := (l i, l j, true) ∈ p.1
  have flag {i j b} (g : (l i, l j, b) ∈ p.1) : D i j ↔ b = true :=
    ⟨fun k => unique_flag s.simple g k, fun e => by subst b; exact g⟩
  have label : Labels p l D := by
    intro u v b m
    obtain ⟨i, rfl⟩ := (defn _).mpr ⟨_, _, m⟩
    obtain ⟨j, rfl⟩ := (defn _).mpr ⟨_, _, s.rev m⟩
    exact ⟨i, j, rfl, rfl, flag m, by simpa using flag (s.rev m)⟩
  obtain ⟨F, chart, edge, cost⟩ := read_map inj h s.simple label
  obtain ⟨x, y, rfl, rfl, _⟩ := label ac
  have active (i) : ∃ j, Edge F i j := by
    obtain ⟨v, b, m⟩ := (defn _).mp ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := (defn _).mpr ⟨_, _, s.rev m⟩
    exact ⟨j, (edge _ _).mpr ⟨b, m⟩⟩
  refine ⟨_, l, F, D, x, y, inj, ⟨chart, active, ?_, ?_, (edge _ _).mpr ⟨_, ac⟩, ?_⟩, ?_⟩
  · intro i j h
    obtain ⟨_, m⟩ := (edge _ _).mp h
    exact (edge _ _).mpr ⟨_, s.rev m⟩
  · intro i j h
    obtain ⟨b, m⟩ := (edge _ _).mp h
    rw [flag m, flag (s.rev m)]
    cases b <;> decide
  · intro i
    obtain ⟨j, g⟩ := active i
    obtain ⟨_, m⟩ := (edge _ _).mp g
    simp only [cost, s.angle m, inj.eq_iff]
    split_ifs <;> rfl
  · intro u v m
    obtain ⟨i, j, rfl, rfl, _⟩ := label m
    exact ⟨i, j, rfl, rfl, (edge _ _).mpr ⟨_, m⟩, m⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch
