/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.LegalPaths

/-!
# Directions at the vertices of a tree

The direction at a vertex `z` towards another vertex `w` is the first edge of the path from `z` to
`w`. This module treats the directions at the vertices of a path, its inner vertices, and the order
of the two ends of an edge on a path.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

variable {G : Type} [Group G]

namespace Tree

variable {V J : Type} [MulAction G V] {T : Tree G V J}

/-- The edge `a` is the first edge of the path from `z` to `w`. -/
@[expose] public def Dir (T : Tree G V J) (z w : V) (a : G × J) : Prop :=
  T.At a z ∧ a ∈ T.sep z w

-- There is a direction from a vertex towards any other vertex.
public theorem exists_dir {z w : V} (h : z ≠ w) : ∃ a, T.Dir z w a := T.exists_first h

-- The direction from one vertex towards another is unique.
public theorem Dir.unique {z w : V} {a b : G × J} (h : T.Dir z w a) (h' : T.Dir z w b) :
    a = b := T.first_unique h.1 h'.1 h.2 h'.2

-- A vertex has no direction towards itself.
public theorem Dir.ne {z w : V} {a : G × J} (h : T.Dir z w a) : z ≠ w := by
  rintro rfl
  have := h.2
  rw [sep_self] at this
  exact this

-- Translation preserves directions.
public theorem Dir.smul {z w : V} {a : G × J} (h : T.Dir z w a) (g : G) :
    T.Dir (g • z) (g • w) (g * a.1, a.2) :=
  ⟨h.1.smul g, by rw [mem_sep_smul]; simpa using h.2⟩

-- A path contains its first vertex.
public theorem btw_left (x y : V) : T.Btw x x y := by
  unfold Btw; rw [sep_self]; exact Set.empty_subset _

-- A path contains its last vertex.
public theorem btw_right (x y : V) : T.Btw x y y := subset_rfl

-- The path from a vertex to itself contains no other vertex.
public theorem Btw.eq_of_self {x u : V} (h : T.Btw x u x) : u = x := by
  unfold Btw at h
  rw [sep_self, Set.subset_empty_iff] at h
  exact (T.eq_of_sep_eq_empty h).symm

-- If `v` lies on the path from `x` to `y`, and `u` on the path from `x` to `v`, then `v` lies on
-- the path from `u` to `y`.
public theorem Btw.right_of_left {x u v y : V} (h : T.Btw x v y) (h' : T.Btw x u v) :
    T.Btw u v y := by
  have h1 := h'.disjoint
  refine btw_of_disjoint (h.disjoint.mono_left ?_)
  rw [h'.sep_right]; exact Set.sdiff_subset

-- Of two vertices on the path from `x` to `y`, one lies on the path from `x` to the other.
public theorem btw_total {x u v y : V} (hu : T.Btw x u y) (hv : T.Btw x v y) :
    T.Btw x u v ∨ T.Btw x v u := by
  by_cases huv : u = v
  · subst huv; exact Or.inl (btw_right _ _)
  by_cases hux : u = x
  · subst hux; exact Or.inl (btw_left _ _)
  obtain ⟨a, ha⟩ := T.exists_dir hux
  obtain ⟨b, hb⟩ := T.exists_dir huv
  by_cases hab : a = b
  · -- `v` is on the side of `x`
    right
    by_cases hvx : v = x
    · subst hvx; exact btw_left _ _
    obtain ⟨c, hc⟩ := T.exists_dir (z := v) hvx
    obtain ⟨d, hd⟩ := T.exists_dir (z := v) (Ne.symm huv)
    by_cases hcd : c = d
    · exfalso
      subst hab
      subst hcd
      have h1 : a ∈ T.sep x y := by
        have := ha.2; rw [sep_comm] at this; exact hu this
      have h2 : a ∉ T.sep u y := Set.disjoint_left.1 hu.disjoint (by rw [sep_comm]; exact ha.2)
      have h3 : a ∈ T.sep v y := by
        have h4 := hb.2
        rw [mem_sep] at h4 ⊢
        rw [mem_sep, not_not] at h2
        rw [← h2]; exact h4.symm
      have h5 : c ∈ T.sep x v := by rw [sep_comm]; exact hc.2
      have h6 : c ∉ T.sep v y := Set.disjoint_left.1 hv.disjoint h5
      have hvy : v ≠ y := by
        rintro rfl; rw [sep_self] at h3; exact h3
      obtain ⟨e, he⟩ := T.exists_dir hvy
      have hne : c ≠ e := by rintro rfl; exact h6 he.2
      have h7 := btw_of_first_ne hd.1 he.1 hd.2 he.2 hne
      exact Set.disjoint_left.1 h7.disjoint hb.2 h3
    · exact btw_of_first_ne hc.1 hd.1 hc.2 hd.2 hcd
  · left
    exact btw_of_first_ne ha.1 hb.1 ha.2 hb.2 hab

-- A vertex which is not on the path from `p` to `q` sees `p` and `q` in the same direction.
public theorem Dir.eq_of_not_btw {z p q : V} {a b : G × J} (ha : T.Dir z p a) (hb : T.Dir z q b)
    (h : ¬ T.Btw p z q) : a = b := by
  by_contra hab
  exact h (btw_of_first_ne ha.1 hb.1 ha.2 hb.2 hab)

-- An inner vertex of a path sees its ends in different directions.
public theorem Dir.ne_of_btw {z p q : V} {a b : G × J} (ha : T.Dir z p a) (hb : T.Dir z q b)
    (h : T.Btw p z q) : a ≠ b := by
  rintro rfl
  exact Set.disjoint_left.1 h.disjoint (by rw [sep_comm]; exact ha.2) hb.2

-- The direction towards the end of a path is the direction towards every vertex on it other than
-- the start.
public theorem Dir.of_btw {z p q : V} {a : G × J} (ha : T.Dir z q a) (h : T.Btw z p q)
    (hp : p ≠ z) : T.Dir z p a := ⟨ha.1, first_of_subset ha.1 ha.2 hp h⟩

-- The direction towards a vertex of a path is the direction towards the end of the path.
public theorem Dir.to_btw {z p q : V} {a : G × J} (ha : T.Dir z p a) (h : T.Btw z p q) :
    T.Dir z q a := ⟨ha.1, h ha.2⟩

/-- The vertex `z` is strictly inside the path from `x` to `y`. -/
@[expose] public def Inner (T : Tree G V J) (x z y : V) : Prop := T.Btw x z y ∧ z ≠ x ∧ z ≠ y

-- Inner vertices of a path do not depend on its orientation.
public theorem Inner.symm {x z y : V} (h : T.Inner x z y) : T.Inner y z x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

-- A vertex is strictly inside a path exactly when it sees the ends in different directions.
public theorem inner_iff {x z y : V} {a b : G × J} (ha : T.Dir z x a) (hb : T.Dir z y b) :
    T.Inner x z y ↔ a ≠ b := by
  constructor
  · intro h; exact ha.ne_of_btw hb h.1
  · intro h; exact ⟨btw_of_first_ne ha.1 hb.1 ha.2 hb.2 h, ha.ne, hb.ne⟩

-- An edge of the path from `x` to `y`, with its ends in order.
public theorem exists_ends {x y : V} {e : G × J} (he : e ∈ T.sep x y) :
    ∃ u u', T.Joins e u u' ∧ T.Btw x u u' ∧ T.Btw u u' y ∧ T.Btw x u y ∧ T.Btw x u' y := by
  have key : ∀ u u', T.Joins e u u' → T.sd e u = T.sd e x →
      T.Btw x u u' ∧ T.Btw u u' y ∧ T.Btw x u y ∧ T.Btw x u' y := by
    intro u u' hj hs
    have hs' : T.sd e u' = T.sd e y := by
      have h1 := hj.sep
      have h2 : e ∈ T.sep u u' := by rw [h1]; rfl
      rw [mem_sep] at he h2
      cases h3 : T.sd e u <;> cases h4 : T.sd e u' <;> cases h5 : T.sd e x <;>
        cases h6 : T.sd e y <;> simp_all
    have h1 : e ∉ T.sep x u := by rw [mem_sep, not_not]; exact hs.symm
    have h2 : e ∉ T.sep u' y := by rw [mem_sep, not_not]; exact hs'
    have h3 : T.Btw x u u' := btw_of_disjoint (by
      rw [hj.sep]; exact Set.disjoint_singleton_right.2 h1)
    have h4 : T.Btw u u' y := btw_of_disjoint (by
      rw [hj.sep]; exact Set.disjoint_singleton_left.2 h2)
    -- the parts before and after `e` are disjoint
    have h5 : T.Btw x u y := by
      by_cases hux : u = x
      · subst hux; exact btw_left _ _
      have hue : T.Dir u y e := ⟨hj.at_left, h4 (by rw [hj.sep]; rfl)⟩
      obtain ⟨a, ha⟩ := T.exists_dir hux
      refine btw_of_first_ne ha.1 hue.1 ha.2 hue.2 ?_
      rintro rfl
      exact h1 (by rw [sep_comm]; exact ha.2)
    refine ⟨h3, h4, h5, ?_⟩
    have h6 : T.sep x u' = T.sep x u ∪ T.sep u u' := h3.sep_eq
    unfold Btw
    rw [h6, h5.sep_eq]
    exact Set.union_subset_union_right _ h4
  have h0 : T.sd e (T.src e) ≠ T.sd e (T.tgt e) := by rw [sd_src, sd_tgt]; decide
  by_cases h : T.sd e (T.src e) = T.sd e x
  · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, key _ _ (Or.inl ⟨rfl, rfl⟩) h⟩
  · have h' : T.sd e (T.tgt e) = T.sd e x := by
      cases h3 : T.sd e (T.src e) <;> cases h4 : T.sd e (T.tgt e) <;> cases h5 : T.sd e x <;>
        simp_all
    exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, key _ _ (Or.inr ⟨rfl, rfl⟩) h'⟩

end Tree

end MetaMathlibExt.FreeSplitting.Internal
