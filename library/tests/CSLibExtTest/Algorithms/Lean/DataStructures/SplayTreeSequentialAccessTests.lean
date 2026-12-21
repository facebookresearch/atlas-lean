/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SplayTreeSequentialAccess

/-!
# Tests for sequential access in splay trees

On the left path `8 → 7 → ⋯ → 1`, the first access costs `7` rotations and the increasing scan
`7 + 4 + 3 + 1 + 3 + 1 + 2 + 1 = 22`, more than one per access but within `23 * 8`. The explicit
bound is applied to every left path and to the empty tree, and the wanted form gives one
constant for every ordered tree with the keys `1, …, n`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SplayTreeSequentialAccessTests

open Cslib.Algorithms.Lean.SplayTree

/-- The left path `n → n - 1 → ⋯ → 1`, whose inorder traversal is `1, …, n`. -/
private def leftPath : Nat → BinaryTree Nat
  | 0 => .nil
  | k + 1 => .node (k + 1) (leftPath k) .nil

private theorem inorder_leftPath (n : Nat) :
    BinarySearchTree.inorder (leftPath n) = List.range' 1 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [leftPath, BinarySearchTree.inorder_node, ih, BinarySearchTree.inorder_nil,
      List.range'_1_concat, Nat.add_comm 1 k]

example : bottomUpRotations 1 (leftPath 8) = 7 := by
  decide

example : (List.range 8).map
    (fun i => bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) (leftPath 8) i)) =
      [7, 4, 3, 1, 3, 1, 2, 1] := by
  decide

example : (∑ i ∈ Finset.range 8,
    bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) (leftPath 8) i)) = 22 := by
  decide

-- The explicit bound holds on every left path, with no ordering hypothesis to discharge.
example (n : Nat) : (∑ i ∈ Finset.range n,
    bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) (leftPath n) i)) ≤ 23 * n :=
  sequential_access_rotations_le n (leftPath n) (inorder_leftPath n)

-- The empty tree has no keys to access.
example : (∑ i ∈ Finset.range 0,
    bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) .nil i)) ≤ 23 * 0 :=
  sequential_access_rotations_le 0 .nil rfl

-- The wanted form gives one constant for all ordered trees with the keys `1, …, n`.
example : ∃ C : Nat, ∀ (n : Nat) (t : BinaryTree Nat), BinarySearchTree.Ordered t →
    BinarySearchTree.inorder t = List.range' 1 n →
      (∑ i ∈ Finset.range n,
        bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) t i)) ≤ C * n :=
  sequential_access_linear

end Cslib.Algorithms.Lean.SplayTreeSequentialAccessTests
