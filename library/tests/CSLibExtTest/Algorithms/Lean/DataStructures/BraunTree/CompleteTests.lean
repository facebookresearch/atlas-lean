/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Tree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.Complete
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree.PriorityQueue

/-!
# Complete / almost-complete tree tests

Concrete computations for `minHeight`, `complete`, and
`acomplete` (all from `BraunTree.Basic`), plus the bridge theorem in
`BraunTree.Complete` (`height_acomplete`) and the `Basic` theorems
(`braun_acomplete`, `acomplete_height_optimal`,
`acomplete_minHeight_log`) applied to small trees.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BraunTree.CompleteTests

open BraunTree
open BinaryTree
open BraunTree.Complete

/-- `minHeight` of a single-node tree and of a chain. -/
example : minHeight (Node Leaf 1 Leaf) = 1 := by decide

example : minHeight (Node (Node Leaf 1 Leaf) 2
    Leaf) = 1 := by decide

/-- `complete` holds for the empty tree and for a perfect tree. -/
example : complete (Leaf : BinaryTree ℕ) := trivial

example : complete (Node (Node Leaf 1 Leaf) 2
    (Node Leaf 3 Leaf)) := by
  exact complete_node.mpr ⟨by rfl,
    complete_node.mpr ⟨by rfl, trivial, trivial⟩,
    complete_node.mpr ⟨by rfl, trivial, trivial⟩⟩

/-- `acomplete` holds for a Braun tree (via `braun_acomplete`). -/
example : acomplete (insert 2 (insert 1 (Leaf : BinaryTree ℕ))) :=
  braun_acomplete (braun_insert 2 (braun_insert 1 trivial))

/-- `height_acomplete` on a small almost-complete tree. -/
example : height (Node Leaf 1
    (Node Leaf 2 Leaf)) =
    Nat.clog 2 (numNodes (Node Leaf 1
      (Node Leaf 2 Leaf)) + 1) := by
  apply height_acomplete
  rw [acomplete_node]
  refine ⟨trivial, ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  rw [acomplete_node]
  exact ⟨trivial, trivial, Or.inl rfl⟩

/-- `Nat.clog 2` values. -/
example : Nat.clog 2 1 = 0 := by decide

example : Nat.clog 2 2 = 1 := by decide

example : Nat.clog 2 8 = 3 := by decide

example : Nat.clog 2 100 = 7 := by decide

/-- `acomplete_height_optimal`: almost-complete trees have minimal height. -/
example : acomplete (insert 2 (insert 1 (Leaf : BinaryTree ℕ))) →
    numNodes (insert 2 (insert 1 (Leaf : BinaryTree ℕ))) ≤
      numNodes (Node Leaf 1
        (Node Leaf 2 Leaf)) →
    height (insert 2 (insert 1 (Leaf : BinaryTree ℕ))) ≤
      height (Node Leaf 1
        (Node Leaf 2 Leaf)) :=
  fun h hs => acomplete_height_optimal h hs

/-- `acomplete_minHeight_log` on a small almost-complete tree. -/
example : minHeight (Node Leaf 1
    (Node Leaf 2 Leaf)) =
    Nat.log2 (numNodes (Node Leaf 1
      (Node Leaf 2 Leaf)) + 1) := by
  apply acomplete_minHeight_log
  rw [acomplete_node]
  refine ⟨trivial, ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  rw [acomplete_node]
  exact ⟨trivial, trivial, Or.inl rfl⟩

end Cslib.Algorithms.Lean.BraunTree.CompleteTests
