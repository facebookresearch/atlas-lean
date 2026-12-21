/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree.BottomUp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range

/-!
# Tests for bottom-up splaying

On the left spine `4 → 3 → 2 → 1`, accessing `1` brings it to the root with right child `4` in
three single rotations, which separates bottom-up pairing from the top-down `SplayTree.splay`,
and the increasing scan `1, 2, 3, 4` costs `3 + 2 + 2 + 1 = 8` rotations.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SplayTreeBottomUpTests

open Cslib.Algorithms.Lean.SplayTree

/-- The left spine `4 → 3 → 2 → 1`. -/
private def spine : BinaryTree Nat :=
  .node 4 (.node 3 (.node 2 (.node 1 .nil .nil) .nil) .nil) .nil

example : bottomUpSplayWithRotations 1 spine =
    (.node 1 .nil (.node 4 (.node 2 .nil (.node 3 .nil .nil)) .nil), 3) := by
  decide

example : (List.range 4).map
    (fun i => bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) spine i)) =
      [3, 2, 2, 1] := by
  decide

example : (∑ i ∈ Finset.range 4,
    bottomUpRotations (i + 1) (bottomUpSplayRun (fun j => j + 1) spine i)) = 8 := by
  decide

example : bottomUpSplayWithRotations 5 (BinaryTree.nil : BinaryTree Nat) = (.nil, 0) := by
  decide

end Cslib.Algorithms.Lean.SplayTreeBottomUpTests
