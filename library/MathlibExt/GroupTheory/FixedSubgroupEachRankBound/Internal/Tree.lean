/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Trees with free edge actions

A tree on which a group `G` acts, freely on the edges and without inversions, given by its set of
vertices and by representatives of the orbits of edges with their two sides. The edges are the
pairs `(g, j)`, where `j` runs over the orbits.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

/-- A tree with an action of `G` that is free on the edges, whose orbits are indexed by `J`. -/
public structure Tree (G V J : Type) [Group G] [MulAction G V] where
  /-- The initial vertex of a representative of an orbit of edges. -/
  o : J → V
  /-- The terminal vertex of a representative of an orbit of edges. -/
  t : J → V
  /-- The side of the representative edge on which a vertex lies. -/
  side : J → V → Bool
  side_o : ∀ j, side j (o j) = false
  side_t : ∀ j, side j (t j) = true
  side_eq : ∀ (j i : J) (g : G), (g, i) ≠ (1, j) → side j (g • o i) = side j (g • t i)
  conn : ∀ h : V → Prop, (∀ (g : G) (j : J), h (g • o j) ↔ h (g • t j)) → ∀ x y, h x → h y

namespace Tree

variable {G V J : Type} [Group G] [MulAction G V] (T : Tree G V J)

/-- The initial vertex of an edge. -/
@[expose] public def src (e : G × J) : V := e.1 • T.o e.2
/-- The terminal vertex of an edge. -/
@[expose] public def tgt (e : G × J) : V := e.1 • T.t e.2
/-- The side of an edge on which a vertex lies. -/
@[expose] public def sd (e : G × J) (x : V) : Bool := T.side e.2 (e.1⁻¹ • x)

/-- The edges separating two vertices. -/
@[expose] public def sep (x y : V) : Set (G × J) := {e | T.sd e x ≠ T.sd e y}

-- An edge separates two vertices when they lie on different sides of it.
public theorem mem_sep {x y : V} {e : G × J} : e ∈ T.sep x y ↔ T.sd e x ≠ T.sd e y := Iff.rfl

-- Translation preserves the sides of edges.
public theorem sd_smul (g : G) (e : G × J) (x : V) : T.sd (g * e.1, e.2) (g • x) = T.sd e x := by
  simp [sd, mul_smul]

private theorem sd_smul' (g : G) (e : G × J) (x : V) :
    T.sd e (g • x) = T.sd (g⁻¹ * e.1, e.2) x := by
  simp [sd, mul_smul]

-- The initial vertex of an edge is on the side `false`.
public theorem sd_src (e : G × J) : T.sd e (T.src e) = false := by
  simp [sd, src, T.side_o]

-- The terminal vertex of an edge is on the side `true`.
public theorem sd_tgt (e : G × J) : T.sd e (T.tgt e) = true := by
  simp [sd, tgt, T.side_t]

-- The two ends of another edge lie on the same side of an edge.
public theorem sd_eq {e e' : G × J} (h : e' ≠ e) : T.sd e (T.src e') = T.sd e (T.tgt e') := by
  have h' : (e.1⁻¹ * e'.1, e'.2) ≠ (1, e.2) := by
    intro h2
    apply h
    rw [Prod.mk.injEq] at h2
    exact Prod.ext (by have := h2.1; rw [inv_mul_eq_one] at this; exact this.symm) h2.2
  have := T.side_eq e.2 e'.2 _ h'
  simpa [sd, src, tgt, mul_smul] using this

-- The initial vertex of a translated edge is the translated initial vertex.
public theorem src_smul (g : G) (e : G × J) : T.src (g * e.1, e.2) = g • T.src e := by
  simp [src, mul_smul]

-- The terminal vertex of a translated edge is the translated terminal vertex.
public theorem tgt_smul (g : G) (e : G × J) : T.tgt (g * e.1, e.2) = g • T.tgt e := by
  simp [tgt, mul_smul]

-- A property that no edge changes holds everywhere or nowhere.
public theorem conn' (h : V → Prop) (hh : ∀ e, h (T.src e) ↔ h (T.tgt e)) {x y : V} (hx : h x) :
    h y := T.conn h (fun g j => hh (g, j)) x y hx

-- The edges separating two vertices do not depend on the order of the vertices.
public theorem sep_comm (x y : V) : T.sep x y = T.sep y x := by
  ext e; simp [mem_sep, ne_comm]

-- No edge separates a vertex from itself.
public theorem sep_self (x : V) : T.sep x x = ∅ := by
  ext e; simp [mem_sep]

-- An edge separating `x` from `z` separates `y` from one of them.
public theorem sep_subset (x y z : V) : T.sep x z ⊆ T.sep x y ∪ T.sep y z := by
  intro e he
  by_contra h
  simp only [Set.mem_union, mem_sep, not_or, not_not] at h
  exact he (h.1.trans h.2)

-- Only the edge itself separates its two ends.
public theorem sep_edge (e : G × J) : T.sep (T.src e) (T.tgt e) = {e} := by
  ext e'
  simp only [mem_sep, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    exact h (T.sd_eq (Ne.symm hne))
  · rintro rfl
    simp [sd_src, sd_tgt]

-- Translation carries separating edges to separating edges.
public theorem mem_sep_smul (g : G) (e : G × J) (x y : V) :
    e ∈ T.sep (g • x) (g • y) ↔ (g⁻¹ * e.1, e.2) ∈ T.sep x y := by
  simp [mem_sep, sd_smul']

-- Only finitely many edges separate two vertices.
public theorem sep_finite (x y : V) : (T.sep x y).Finite := by
  refine T.conn' (fun z => (T.sep x z).Finite) (fun e => ?_) (x := x) (by simp [sep_self])
  have h1 := T.sep_edge e
  constructor
  · intro h
    exact (h.union (h1 ▸ Set.finite_singleton e)).subset (T.sep_subset _ _ _)
  · intro h
    have h2 : (T.sep (T.tgt e) (T.src e)).Finite := by
      rw [sep_comm, h1]; exact Set.finite_singleton e
    exact (h.union h2).subset (T.sep_subset _ _ _)

/-- An edge is at a vertex. -/
@[expose] public def At (e : G × J) (x : V) : Prop := T.src e = x ∨ T.tgt e = x

/-- The ends of the edge are `x` and `y`, in one of the two orders. -/
@[expose] public def Joins (e : G × J) (x y : V) : Prop :=
  (T.src e = x ∧ T.tgt e = y) ∨ (T.tgt e = x ∧ T.src e = y)

-- An edge joins its ends in both orders.
public theorem Joins.symm {T : Tree G V J} {e : G × J} {x y : V} (h : T.Joins e x y) :
    T.Joins e y x := h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩

-- An edge that joins two vertices is at the first one.
public theorem Joins.at_left {T : Tree G V J} {e : G × J} {x y : V} (h : T.Joins e x y) :
    T.At e x := h.elim (fun h => Or.inl h.1) fun h => Or.inr h.1

-- An edge at a vertex joins it to some vertex.
public theorem At.exists_joins {T : Tree G V J} {e : G × J} {x : V} (h : T.At e x) :
    ∃ y, T.Joins e x y := h.elim (fun h => ⟨_, Or.inl ⟨h, rfl⟩⟩) fun h => ⟨_, Or.inr ⟨h, rfl⟩⟩

-- Only the edge itself separates two vertices joined by an edge.
public theorem Joins.sep {T : Tree G V J} {e : G × J} {x y : V} (h : T.Joins e x y) :
    T.sep x y = {e} := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact T.sep_edge e
  · rw [sep_comm]; exact T.sep_edge e

-- Two vertices joined by an edge are different.
public theorem Joins.ne {T : Tree G V J} {e : G × J} {x y : V} (h : T.Joins e x y) : x ≠ y := by
  rintro rfl
  have := h.sep
  rw [sep_self] at this
  exact (Set.singleton_ne_empty e) this.symm

-- Translation preserves the relation that an edge joins two vertices.
public theorem Joins.smul {T : Tree G V J} {e : G × J} {x y : V} (h : T.Joins e x y) (g : G) :
    T.Joins (g * e.1, e.2) (g • x) (g • y) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact Or.inl ⟨T.src_smul g e, T.tgt_smul g e⟩
  · exact Or.inr ⟨T.tgt_smul g e, T.src_smul g e⟩

-- Passing an edge changes only the side of that edge.
public theorem Joins.sd {T : Tree G V J} {e a : G × J} {x y : V} (h : T.Joins e x y) :
    T.sd a x = T.sd a y ↔ a ≠ e := by
  have := h.sep
  have h2 : a ∈ T.sep x y ↔ a = e := by rw [this]; rfl
  rw [mem_sep] at h2
  constructor
  · intro h3 h4; exact (h2.2 h4) h3
  · intro h3; by_contra h4; exact h3 (h2.1 h4)

-- From a vertex, some edge leads towards any other vertex.
public theorem exists_first {x y : V} (h : x ≠ y) : ∃ a, T.At a x ∧ a ∈ T.sep x y := by
  have key : y = x ∨ ∃ a, T.At a x ∧ a ∈ T.sep x y := by
    refine T.conn' (fun z => z = x ∨ ∃ a, T.At a x ∧ a ∈ T.sep x z) ?_ (x := x) (Or.inl rfl)
    have main : ∀ e u v, T.Joins e u v → (u = x ∨ ∃ a, T.At a x ∧ a ∈ T.sep x u) →
        (v = x ∨ ∃ a, T.At a x ∧ a ∈ T.sep x v) := by
      intro e u v huv hu
      rcases hu with rfl | ⟨a, ha, hau⟩
      · exact Or.inr ⟨e, huv.at_left, by rw [huv.sep]; rfl⟩
      · by_cases hae : a = e
        · subst hae
          obtain ⟨z, hz⟩ := ha.exists_joins
          left
          rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ha with h3 | h3
          · exfalso; rw [← h1, h3, sep_self] at hau; exact hau
          · rw [← h2, h3]
          · rw [← h2, h3]
          · exfalso; rw [← h1, h3, sep_self] at hau; exact hau
        · refine Or.inr ⟨a, ha, ?_⟩
          rw [mem_sep] at hau ⊢
          rwa [← (huv.sd.2 hae)]
    exact fun e => ⟨main e _ _ (Or.inl ⟨rfl, rfl⟩), main e _ _ (Or.inr ⟨rfl, rfl⟩)⟩
  exact key.resolve_left (Ne.symm h)

-- Two vertices that no edge separates are equal.
public theorem eq_of_sep_eq_empty {x y : V} (h : T.sep x y = ∅) : x = y := by
  by_contra hne
  obtain ⟨a, -, ha⟩ := T.exists_first hne
  rw [h] at ha
  exact ha

-- At most one edge at a vertex leads towards a given vertex.
public theorem first_unique {x y : V} {a b : G × J} (ha : T.At a x) (hb : T.At b x)
    (hay : a ∈ T.sep x y) (hby : b ∈ T.sep x y) : a = b := by
  by_contra hab
  have key : ¬ (a ∈ T.sep x y ∧ b ∈ T.sep x y) := by
    refine T.conn' (fun z => ¬ (a ∈ T.sep x z ∧ b ∈ T.sep x z)) ?_ (x := x) (by simp [sep_self])
    have main : ∀ e u v, T.Joins e u v → ¬ (a ∈ T.sep x u ∧ b ∈ T.sep x u) →
        ¬ (a ∈ T.sep x v ∧ b ∈ T.sep x v) := by
      rintro e u v huv hu ⟨h1, h2⟩
      -- if the edge is neither `a` nor `b` nothing changes
      by_cases hae : a = e
      · subst hae
        have hbe : b ≠ a := Ne.symm hab
        have h3 : b ∈ T.sep x u := by
          rw [mem_sep] at h2 ⊢; rwa [huv.sd.2 hbe]
        have hux : u = x ∨ v = x := by
          rcases huv with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases ha with r | r
          · exact Or.inl (p.symm.trans r)
          · exact Or.inr (q.symm.trans r)
          · exact Or.inr (q.symm.trans r)
          · exact Or.inl (p.symm.trans r)
        rcases hux with rfl | rfl
        · rw [sep_self] at h3; exact h3
        · rw [sep_self] at h1; exact h1
      · have h3 : a ∈ T.sep x u := by
          rw [mem_sep] at h1 ⊢; rwa [huv.sd.2 hae]
        by_cases hbe : b = e
        · subst hbe
          have hux : u = x ∨ v = x := by
            rcases huv with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hb with r | r
            · exact Or.inl (p.symm.trans r)
            · exact Or.inr (q.symm.trans r)
            · exact Or.inr (q.symm.trans r)
            · exact Or.inl (p.symm.trans r)
          rcases hux with rfl | rfl
          · rw [sep_self] at h3; exact h3
          · rw [sep_self] at h1; exact h1
        · have h4 : b ∈ T.sep x u := by
            rw [mem_sep] at h2 ⊢; rwa [huv.sd.2 hbe]
          exact hu ⟨h3, h4⟩
    exact fun e => ⟨main e _ _ (Or.inl ⟨rfl, rfl⟩), main e _ _ (Or.inr ⟨rfl, rfl⟩)⟩
  exact key ⟨hay, hby⟩

-- Moving along the first edge removes it.
public theorem Joins.sep_eq {T : Tree G V J} {a : G × J} {x x' y : V} (h : T.Joins a x x')
    (ha : a ∈ T.sep x y) : T.sep x' y = T.sep x y \ {a} := by
  ext e
  simp only [mem_sep, Set.mem_sdiff, Set.mem_singleton_iff]
  rw [mem_sep] at ha
  by_cases hea : e = a
  · subst hea
    have h1 : ¬ (T.sd e x = T.sd e x') := fun h2 => (h.sd.1 h2) rfl
    simp only [not_true_eq_false, and_false, iff_false, not_not]
    revert ha h1
    cases T.sd e x <;> cases T.sd e x' <;> cases T.sd e y <;> simp
  · rw [← h.sd.2 hea]; simp [hea]

-- The path from a vertex of a path to its end consists of the remaining edges.
public theorem sep_of_subset {x x' y : V} (h : T.sep x x' ⊆ T.sep x y) :
    T.sep x' y = T.sep x y \ T.sep x x' := by
  ext e
  have h1 := @h e
  simp only [mem_sep, Set.mem_sdiff] at h1 ⊢
  revert h1
  cases T.sd e x <;> cases T.sd e x' <;> cases T.sd e y <;> simp

/-- Every orbit of vertices meets both sides of every edge. -/
@[expose] public def Thick : Prop := ∀ (v : V) (a : G × J) (s : Bool), ∃ g : G, T.sd a (g • v) = s

variable {T} in
-- In a thick tree at least two edges meet at each end of an edge.
public theorem Thick.exists_other (hT : T.Thick) {a : G × J} {x : V} (ha : T.At a x) :
    ∃ e, T.At e x ∧ e ≠ a := by
  by_contra hcon
  have hcon : ∀ e, T.At e x → e = a := fun e he => by
    by_contra h
    exact hcon ⟨e, he, h⟩
  obtain ⟨y, hy⟩ := ha.exists_joins
  obtain ⟨g, hg⟩ := hT y a (T.sd a x)
  have hgy : g • y ≠ x := by
    intro h
    have h1 := hy.smul g
    rw [h] at h1
    have h2 := hcon _ h1.symm.at_left
    have h3 : g = 1 := by simpa using congrArg Prod.fst h2
    rw [h3, one_smul] at h
    exact hy.ne h.symm
  obtain ⟨b, hb, hb'⟩ := T.exists_first (Ne.symm hgy)
  rw [hcon b hb, mem_sep, hg] at hb'
  exact hb' rfl

section Length

variable (l : J → ℝ)

/-- The length of the path between two vertices, for given lengths of the edges. -/
@[expose] public noncomputable def len (x y : V) : ℝ :=
  ∑ e ∈ (T.sep_finite x y).toFinset, l e.2

-- The length of a path does not depend on its orientation.
public theorem len_comm (x y : V) : T.len l x y = T.len l y x := by
  unfold len; congr 1; ext e; simp [T.sep_comm x y]

-- The path from a vertex to itself has length zero.
public theorem len_self (x : V) : T.len l x x = 0 := by
  unfold len
  rw [Finset.sum_eq_zero]
  intro e he
  simp [sep_self] at he

-- If the lengths of the edges are nonnegative, so are the lengths of the paths.
public theorem len_nonneg {l : J → ℝ} (hl : ∀ j, 0 ≤ l j) (x y : V) : 0 ≤ T.len l x y :=
  Finset.sum_nonneg fun e _ => hl e.2

-- If the lengths of the edges are nonnegative, every edge of a path is at most as long as the path.
public theorem le_len {l : J → ℝ} (hl : ∀ j, 0 ≤ l j) {x y : V} {e : G × J} (he : e ∈ T.sep x y) :
    l e.2 ≤ T.len l x y :=
  Finset.single_le_sum (f := fun e : G × J => l e.2) (fun e _ => hl e.2) (by simpa using he)

-- Translation preserves the lengths of paths.
public theorem len_smul (g : G) (x y : V) : T.len l (g • x) (g • y) = T.len l x y := by
  unfold len
  refine Finset.sum_bij (fun e _ => (g⁻¹ * e.1, e.2)) ?_ ?_ ?_ ?_
  · intro e he
    simpa [mem_sep_smul] using he
  · intro e _ e' _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel h.1) h.2
  · intro e he
    refine ⟨(g * e.1, e.2), ?_, by simp⟩
    simpa [mem_sep_smul] using he
  · intro e _; rfl

-- The path given by one edge is as long as the edge.
public theorem Joins.len {T : Tree G V J} {e : G × J} {x y : V} (h : T.Joins e x y) :
    T.len l x y = l e.2 := by
  have : (T.sep_finite x y).toFinset = {e} := by ext a; simp [h.sep]
  unfold Tree.len
  rw [this, Finset.sum_singleton]

-- The length of a path is the length of its first edge plus the length of the rest of the path.
public theorem Joins.len_eq {T : Tree G V J} {a : G × J} {x x' y : V} (h : T.Joins a x x')
    (ha : a ∈ T.sep x y) : T.len l x y = l a.2 + T.len l x' y := by
  classical
  have h1 : (T.sep_finite x' y).toFinset = (T.sep_finite x y).toFinset.erase a := by
    ext e; simp [h.sep_eq ha, and_comm]
  unfold Tree.len
  rw [h1, Finset.add_sum_erase _ (fun e : G × J => l e.2) (by simpa using ha)]

-- The length of a path is the sum of the lengths of its two parts at any of its vertices.
public theorem len_of_subset {x x' y : V} (h : T.sep x x' ⊆ T.sep x y) :
    T.len l x y = T.len l x x' + T.len l x' y := by
  classical
  have h1 : (T.sep_finite x' y).toFinset =
      (T.sep_finite x y).toFinset \ (T.sep_finite x x').toFinset := by
    ext e; simp [T.sep_of_subset h]
  unfold Tree.len
  rw [h1, add_comm, Finset.sum_sdiff (by simpa using h)]

end Length

end Tree

end MetaMathlibExt.FreeSplitting.Internal
