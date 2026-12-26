/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.AvlTree.Complexity
public import Mathlib.Data.Nat.Log

/-!
# Accounting for the two AVL trees of the sweep

We count real-RAM arithmetic, comparisons and indexed reads in addition to the operations of
`AvlTree`. The cost and space fields are observations, not data accessed by the algorithm.
In particular, measuring a tree's size does not stand for a traversal by the machine.

One tree arena holds ten words per node (two pointers, height and room for a tagged event
with two indices and two coordinates). A path frame reserves eighteen words for arguments,
continuations and temporary keys, and three ten-word nodes for the largest double rotation.
The bottom slot also covers inserting a leaf. Successor search and removal in deletion are
sequential and reuse the same path. Old paths are reclaimed at each update. A sequence uses
the maximum arena capacity, not the sum of all its allocations.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann.AVL

open AvlTree (CacheCorrect Balanced Valid size)

variable {α : Type} {n : ℕ}

/-- A result, its operation count, and the maximum number of words reserved while producing it. -/
structure Measured (α : Type) where
  ret : α
  work : ℕ
  peak : ℕ

/-- Words for a tree and a path of its cached height, including a bottom frame. -/
def arena (t : AvlTree.Tree α) : ℕ := 10 * size t + 48 * (AvlTree.height t + 1)

/-- The logarithmic factor for a tree of at most `4 * n + 2` nodes. -/
def levels (n : ℕ) : ℕ := 1 + Nat.log2 (4 * n + 3)

/-- Space for one arena when up to two insertions follow a boundary with at most `4 * n` keys. -/
def room (n : ℕ) : ℕ := 58 * (4 * n + 2) + 48

/-- For a tree with correct height caches and at most `4 * n + 2` nodes, the tree and its
reserved path fit in `room n` words by `BinaryTree.height_le_numNodes`. -/
theorem arena_le {t : AvlTree.Tree α} (hc : CacheCorrect t) (hs : size t ≤ 4 * n + 2) :
    arena t ≤ room n := by
  have hb : AvlTree.height t ≤ size t := by
    rw [AvlTree.height_eq_of_cacheCorrect hc]
    exact BinaryTree.height_le_numNodes _
  unfold arena room
  omega

/-- The height of a balanced tree with correct caches and at most `4 * n + 2` nodes is at
most twice `levels n`, by `AvlTree.height_le_log2`. -/
theorem height_le {t : AvlTree.Tree α} (hc : CacheCorrect t) (hb : Balanced t)
    (hs : size t ≤ 4 * n + 2) : AvlTree.height t ≤ 2 * levels n := by
  have h := AvlTree.height_le_log2 hc hb
  have hm := Nat.log_mono_right (b := 2) (show size t + 1 ≤ 4 * n + 3 by omega)
  unfold levels
  rw [Nat.log2_eq_log_two] at h ⊢
  omega

/-- Charge insertion or deletion and the arithmetic of comparing its keys. `containsT`
counts precisely the search descent shared by these updates, one visit and one or two tests
per visited node. We charge `fee` per such tick, including the visit, in addition to the AVL
operation itself. The leftmost traversals below a matched key have no key comparisons. -/
def edit [LinearOrder α] (fee : ℕ) (add : Bool) (k : α) (t : AvlTree.Tree α) :
    Measured (AvlTree.Tree α) :=
  let op := if add then AvlTree.insertT k t else AvlTree.deleteT k t
  ⟨op.ret, op.time + fee * (AvlTree.containsT k t).time, arena t⟩

/-- An edit in a valid tree with at most `4 * n + 2` keys preserves validity and costs
at most `16 + 6 * fee` times `levels n` with at most `room n` words in its arena. -/
theorem edit_spec [LinearOrder α] (fee : ℕ) (add : Bool) (k : α) {t : AvlTree.Tree α}
    (hv : Valid t) (hs : size t ≤ 4 * n + 2) :
    Valid (edit fee add k t).ret ∧ (edit fee add k t).work ≤ (16 + 6 * fee) * levels n ∧
      (edit fee add k t).peak ≤ room n := by
  have hm : Nat.log2 (size t + 1) + 1 ≤ levels n := by
    unfold levels
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    have := Nat.log_mono_right (b := 2) (show size t + 1 ≤ 4 * n + 3 by omega)
    omega
  have hc := (AvlTree.time_containsT_le_log2 k hv.2.1 hv.2.2).trans (Nat.mul_le_mul_left 6 hm)
  refine ⟨?_, ?_, arena_le hv.2.1 hs⟩
  · cases add
    · simpa only [edit, Bool.false_eq_true, ite_false, AvlTree.ret_deleteT] using
        (AvlTree.valid_delete (x := k) hv)
    · simpa only [edit, ite_true, AvlTree.ret_insertT] using (AvlTree.valid_insert (x := k) hv)
  · rw [Nat.add_mul, Nat.mul_comm 6 fee, Nat.mul_assoc]
    apply Nat.add_le_add _ (Nat.mul_le_mul_left fee hc)
    apply le_trans _ (Nat.mul_le_mul_left 16 hm)
    cases add
    · exact AvlTree.time_deleteT_le_log2 k hv.2.1 hv.2.2
    · exact AvlTree.time_insertT_le_log2 k hv.2.1 hv.2.2

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann.AVL
