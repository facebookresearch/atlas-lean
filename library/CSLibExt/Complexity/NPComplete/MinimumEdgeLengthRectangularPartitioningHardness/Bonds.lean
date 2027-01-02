/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Core
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Count adjacencies, not boundary segments

Each adjacency has a canonical base cell. Subtracting those retained by rectangles gives
exactly the cut length, even if some rectangles are empty. This allows the same accounting
on a tile, a whole board, and the samples of a dilated board.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Core

@[expose] public section

/-- A pair of cells one unit apart, given by its base and its axis (`true` for vertical). -/
abbrev Edge := Cell × Bool

/-- One positive step from `p` along axis `v`. -/
def step (p : Cell) (v : Bool) : Cell := if v then (p.1, p.2 + 1) else (p.1 + 1, p.2)

/-- All horizontal and vertical adjacencies within `P`, each counted once. -/
def adj (P : Finset Cell) : Finset Edge :=
  (P ×ˢ Finset.univ).filter fun e => step e.1 e.2 ∈ P

/-- Membership in `adj` requires precisely both endpoints. -/
@[simp] theorem mem_adj {P : Finset Cell} {e : Edge} :
    e ∈ adj P ↔ e.1 ∈ P ∧ step e.1 e.2 ∈ P := by
  simp [adj]

/-- Pairs retained within at least one listed rectangle. -/
def kept (rs : List Rect) : Finset Edge :=
  rs.toFinset.biUnion fun r => adj (footprint r).toFinset

/-- A retained pair has a common rectangle. -/
@[simp] theorem mem_kept {rs : List Rect} {e : Edge} :
    e ∈ kept rs ↔ ∃ r ∈ rs, inRect r e.1 ∧ inRect r (step e.1 e.2) := by
  simp only [kept, Finset.mem_biUnion, List.mem_toFinset, mem_adj, mem_footprint]

/-- The base cells of the cuts along one axis in a finite figure. -/
def cut (P : Finset Cell) (rs : List Rect) (v : Bool) : Finset Cell :=
  P.filter fun p => step p v ∈ P ∧ (p, v) ∉ kept rs

/-- Membership in the cuts along one axis. -/
@[simp] theorem mem_cut {P : Finset Cell} {rs : List Rect} {p : Cell} {v : Bool} :
    p ∈ cut P rs v ↔ p ∈ P ∧ step p v ∈ P ∧ (p, v) ∉ kept rs := by
  exact Finset.mem_filter

end

private theorem card_axes {E : Finset Edge} {f : Bool → Finset Cell}
    (h : ∀ p v, (p, v) ∈ E ↔ p ∈ f v) : E.card = (f false).card + (f true).card := by
  let emb (v : Bool) : Cell ↪ Edge := ⟨fun p => (p, v), fun _ _ e => congrArg Prod.fst e⟩
  have mem (p v w) : (p, v) ∈ (f w).map (emb w) ↔ p ∈ f w ∧ w = v := by
    rw [Finset.mem_map]
    change (∃ q ∈ f w, (q, w) = (p, v)) ↔ _
    simp only [Prod.mk.injEq]
    grind
  have eq : E = (f false).map (emb false) ∪ (f true).map (emb true) := by
    ext ⟨p, v⟩
    cases v <;> simp only [h, Finset.mem_union, mem] <;> simp
  rw [eq, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  apply Finset.disjoint_left.mpr
  rintro ⟨p, v⟩ hp hq
  exact Bool.false_ne_true ((mem _ _ _ |>.mp hp).2.trans (mem _ _ _ |>.mp hq).2.symm)

private theorem card_rect (r : Rect) : (adj (footprint r).toFinset).card = bonds r := by
  obtain ⟨x, y, w, h⟩ := r
  let f (v : Bool) := Finset.Ico x (x + (if v then w else w - 1)) ×ˢ
    Finset.Ico y (y + (if v then h - 1 else h))
  rw [card_axes (f := f)]
  · simp [f, Finset.card_product, bonds]
  · intro p v
    cases v <;> simp [f, mem_footprint, inRect, step] <;> omega

/-- The number of retained adjacencies for pairwise disjoint rectangles is the sum of
the individual adjacency counts. -/
public theorem card_kept {rs : List Rect} (h : rs.Pairwise RectDisjoint) :
    (kept rs).card = (rs.map bonds).sum := by
  induction rs with
  | nil => simp [kept]
  | cons r rs ih =>
    obtain ⟨hd, ht⟩ := List.pairwise_cons.mp h
    have disj : Disjoint (adj (footprint r).toFinset) (kept rs) := by
      apply Finset.disjoint_left.mpr
      intro e he hk
      obtain ⟨t, ht, hp, _⟩ := mem_kept.mp hk
      exact hd t ht e.1 ⟨mem_footprint.mp (List.mem_toFinset.mp (mem_adj.mp he).1), hp⟩
    have eq : kept (r :: rs) = adj (footprint r).toFinset ∪ kept rs := by
      simp [kept]
    rw [eq, Finset.card_union_of_disjoint disj, ih ht, card_rect, List.map_cons, List.sum_cons]

/-- With no repeated cells, the list-based edge length counts exactly the two cut sets. -/
public theorem length_cuts {P : List Cell} (h : P.Nodup) (rs : List Rect) :
    edgeLength P rs = (cut P.toFinset rs false).card + (cut P.toFinset rs true).card := by
  have axis (v : Bool) : (P.filter fun p => decide (step p v ∈ P) &&
      !rs.any fun r => inRect r p && inRect r (step p v)).length = (cut P.toFinset rs v).card := by
    rw [← List.toFinset_card_of_nodup (h.filter _), List.toFinset_filter]
    congr 1
    ext p
    simp [← Bool.not_eq_true, List.any_eq_true]
  exact congrArg₂ (· + ·) (axis false) (axis true)

/-- All adjacencies retained by rectangles of a partition belong to the figure. -/
public theorem kept_subset {P : List Cell} {rs : List Rect} (h : IsRectPartition P rs) :
    kept rs ⊆ adj P.toFinset := by
  intro e he
  obtain ⟨r, hr, hp, hq⟩ := mem_kept.mp he
  exact mem_adj.mpr ⟨List.mem_toFinset.mpr (h.1 r hr _ hp), List.mem_toFinset.mpr (h.1 r hr _ hq)⟩

/-- For a partition of a duplicate-free figure, cut and retained pairs exhaust the adjacencies. -/
public theorem length_add_kept {P : List Cell} (hp : P.Nodup) {rs : List Rect}
    (h : IsRectPartition P rs) : edgeLength P rs + (kept rs).card = (adj P.toFinset).card := by
  rw [← Finset.card_sdiff_add_card_eq_card (kept_subset h), length_cuts hp]
  congr 1
  exact (card_axes (f := cut P.toFinset rs) (by simp [and_assoc])).symm

/-- The aggregate number of adjacencies is at most twice the number of cells in `P`. -/
public theorem card_adj_le (P : Finset Cell) : (adj P).card ≤ 2 * P.card := by
  unfold adj
  exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_product, mul_comm])

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Core
