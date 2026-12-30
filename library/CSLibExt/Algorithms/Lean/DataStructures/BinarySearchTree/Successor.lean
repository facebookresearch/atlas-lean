/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree

import Mathlib.Order.MinMax

/-!
# Successor and predecessor queries in binary search trees

The successor of a key `x` is the least stored key strictly greater than `x`, and the
predecessor the greatest stored key strictly smaller than `x`; each is `none` exactly
when no such key exists. Like `rank` and `select`, these are traversal specifications
via the inorder traversal; they claim no navigation cost.
-/

set_option autoImplicit false

universe u

@[expose] public section

namespace Cslib.Algorithms.Lean
namespace BinarySearchTree

/-- Decidable membership in a binary tree, by structural recursion. Needed to elaborate
the `if x ∈ tree` test in `successor`; it must be public because a public definition
cannot reference a private declaration. -/
public instance instDecidableMemBinaryTree_cSLibExt {α : Type u} [LinearOrder α] (x : α)
    (tree : BinaryTree α) :
    Decidable (x ∈ tree) :=
  match tree with
  | .nil => isFalse (by simp)
  | .node key left right =>
      match instDecidableMemBinaryTree_cSLibExt x left, decEq x key,
        instDecidableMemBinaryTree_cSLibExt x right with
      | isTrue h1, _, _ => isTrue (mem_node.mpr (Or.inl h1))
      | _, isTrue h2, _ => isTrue (mem_node.mpr (Or.inr (Or.inl h2)))
      | _, _, isTrue h3 => isTrue (mem_node.mpr (Or.inr (Or.inr h3)))
      | isFalse h1, isFalse h2, isFalse h3 =>
          isFalse (by simp [mem_node, h1, h2, h3])

/-- **Successor in a binary search tree.** For a linearly ordered type `α`, a key
`x` and a binary tree `t`, the successor of `x` in `t` is the entry of the
inorder traversal of `t` at the position `rank x t` advanced past `x` itself
when present; equivalently the least key of `t` strictly greater than `x` on
ordered trees. This is a traversal specification; it claims no navigation cost. -/
public def successor {α : Type u} [LinearOrder α] (x : α) (tree : BinaryTree α) : Option α :=
  select tree (rank x tree + if x ∈ tree then 1 else 0)

-- The first block has length `rank x tree`; the middle block accounts for the successor offset.
private theorem inorder_split {α : Type u} [LinearOrder α] {tree : BinaryTree α}
    (hTree : Ordered tree) (x : α) :
    inorder tree = (inorder tree).filter (· < x) ++ (if x ∈ tree then [x] else []) ++
      (inorder tree).filter (x < ·) := by
  have h := ordered_inorder hTree
  have hs : List.Pairwise (· < ·) ((inorder tree).filter (· < x) ++
      (if x ∈ tree then [x] else []) ++ (inorder tree).filter (x < ·)) := by
    have hlo := h.filter (fun a => decide (a < x))
    have hhi := h.filter (fun a => decide (x < a))
    split <;> simp [List.pairwise_append, hlo, hhi] <;> grind
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => (lt_asymm hab hba).elim) h hs ?_
  rw [List.perm_ext_iff_of_nodup h.nodup hs.nodup]
  intro a
  split <;> simp [mem_inorder] <;> grind

private theorem successor_eq_min? {α : Type u} [LinearOrder α] {tree : BinaryTree α}
    (hTree : Ordered tree) (x : α) :
    successor x tree = ((inorder tree).filter (x < ·)).min? := by
  have hs := (ordered_inorder hTree).filter (fun a => decide (x < a))
  have hindex : rank x tree + (if x ∈ tree then 1 else 0) =
      ((inorder tree).filter (· < x) ++ (if x ∈ tree then [x] else [])).length := by
    rw [List.length_append, rank_eq_count_inorder]
    split <;> rfl
  conv_lhs => rw [successor, select_eq_getElem?_inorder, inorder_split hTree x]
  rw [hindex, List.getElem?_append_right (le_refl _), Nat.sub_self, ← List.head?_eq_getElem?]
  exact (List.min?_eq_head? (hs.imp fun h => min_eq_left h.le)).symm

public theorem successor_eq_some_iff {α : Type u} [LinearOrder α] {x y : α}
    {tree : BinaryTree α} (hTree : Ordered tree) :
    successor x tree = some y ↔
      y ∈ tree ∧ x < y ∧ ∀ z ∈ tree, x < z → y ≤ z := by
  rw [successor_eq_min? hTree, List.min?_eq_some_iff]
  simp [mem_inorder, and_assoc]

public theorem successor_eq_none_iff {α : Type u} [LinearOrder α] {x : α}
    {tree : BinaryTree α} (hTree : Ordered tree) :
    successor x tree = none ↔ ∀ y ∈ tree, y ≤ x := by
  simp [successor_eq_min? hTree, List.filter_eq_nil_iff, mem_inorder]

/-- **Predecessor in a binary search tree.** For a linearly ordered type `α`, a
key `x` and a binary tree `t`, the predecessor of `x` in `t` is the last entry
of the inorder traversal of `t` that is strictly less than `x`; equivalently
the greatest key of `t` strictly smaller than `x` on ordered trees. This is a
traversal specification; it claims no navigation cost. -/
public def predecessor {α : Type u} [LinearOrder α] (x : α) (tree : BinaryTree α) :
    Option α :=
  if h : 0 < rank x tree then select tree (rank x tree - 1) else none

private theorem predecessor_eq_max? {α : Type u} [LinearOrder α] {tree : BinaryTree α}
    (hTree : Ordered tree) (x : α) :
    predecessor x tree = ((inorder tree).filter (· < x)).reverse.max? := by
  have hs := (ordered_inorder hTree).filter (fun a => decide (a < x))
  rw [List.max?_eq_head? (List.pairwise_reverse.mpr (hs.imp fun h => max_eq_left h.le)),
    ← List.getLast?_eq_head?_reverse, predecessor]
  split
  · rename_i hpos
    conv_lhs => rw [select_eq_getElem?_inorder, inorder_split hTree x, List.append_assoc]
    rw [rank_eq_count_inorder, List.getElem?_append_left (Nat.sub_lt hpos Nat.zero_lt_one),
      List.getLast?_eq_getElem?]
  · rename_i hzero
    rw [eq_comm, List.getLast?_eq_none_iff]
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hzero)

public theorem predecessor_eq_some_iff {α : Type u} [LinearOrder α] {x y : α}
    {tree : BinaryTree α} (hTree : Ordered tree) :
    predecessor x tree = some y ↔
      y ∈ tree ∧ y < x ∧ ∀ z ∈ tree, z < x → z ≤ y := by
  rw [predecessor_eq_max? hTree, List.max?_eq_some_iff]
  simp [mem_inorder, and_assoc]

public theorem predecessor_eq_none_iff {α : Type u} [LinearOrder α] {x : α}
    {tree : BinaryTree α} (hTree : Ordered tree) :
    predecessor x tree = none ↔ ∀ y ∈ tree, x ≤ y := by
  simp [predecessor_eq_max? hTree, List.filter_eq_nil_iff, mem_inorder]

end BinarySearchTree
end Cslib.Algorithms.Lean
end
