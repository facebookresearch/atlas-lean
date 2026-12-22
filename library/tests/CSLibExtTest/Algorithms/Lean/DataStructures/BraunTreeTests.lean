/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Tree.Basic
public import CSLibExt.Algorithms.Lean.DataStructures.BraunTree

/-!
# Braun-tree regression tests

Concrete computations for the core Braun-tree priority queue:
`insert`, `delLeft`, `siftDown`, `delMin`, `SplayTree.root?`, `isEmpty`,
together with the invariant and multiset preservation theorems
applied to small trees. All checks are kernel-checked `example`s
using the public API; well-founded-recursive functions are unfolded
with their equation lemmas (`simp [siftDown, ...]`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BraunTreeTests

open BraunTree
open BinaryTree

/-- `insert` into the empty tree. -/
example : insert 1 (Leaf : BinaryTree ℕ) =
    Node Leaf 1 Leaf := by decide

/-- `insert` adds one occurrence to the multiset (theorem application). -/
example : msetTree (insert 2 (insert 1 (Leaf : BinaryTree ℕ))) =
    ({1, 2} : Multiset ℕ) := by
  decide

/-- `insert` preserves `braun` and `CartesianTree.HeapOrdered` (theorem applications). -/
example : braun (insert 2 (insert 1 (Leaf : BinaryTree ℕ))) :=
  braun_insert 2 (braun_insert 1 trivial)

example : CartesianTree.HeapOrdered (insert 2 (insert 1 (Leaf : BinaryTree ℕ))) :=
  heap_insert 2 (heap_insert 1 trivial)

/-- `delLeft` removes the leftmost element. -/
example : delLeft (Node Leaf 1
    (Node Leaf 2 Leaf)) =
    some (1, Node Leaf 2 Leaf) := by decide

/-- `delLeft` on the empty tree is `none`. -/
example : delLeft (Leaf : BinaryTree ℕ) = none := by decide

/-- `SplayTree.root?` returns the minimum. -/
example : SplayTree.root? (insert 2 (insert 1 (Leaf : BinaryTree ℕ))) = some 1 := by
  decide

/-- `SplayTree.root?` on the empty tree is `none`. -/
example : SplayTree.root? (Leaf : BinaryTree ℕ) = none := by decide

/-- `isEmpty` on the empty and non-empty trees. -/
example : isEmpty (Leaf : BinaryTree ℕ) = true := by decide

example : isEmpty (Node Leaf 1 Leaf) = false := by
  decide

/-- `siftDown` with a smaller element on top. -/
example : siftDown (Node Leaf 2 Leaf) 1
    Leaf =
    Node (Node Leaf 2 Leaf) 1
      Leaf := by
  simp [siftDown]

/-- `delMin` removes the minimum. -/
example : delMin (insert 2 (insert 1 (Leaf : BinaryTree ℕ))) =
    Node Leaf 2 Leaf := by
  simp [delMin, delLeft, BraunTree.insert, siftDown]

/-- `delMin` sifts down through two levels. -/
example : delMin (Node (Node (Node Leaf 4 Leaf) 2
    Leaf) 1 (Node Leaf 3 Leaf)) =
    Node (Node Leaf 3 Leaf) 2
      (Node Leaf 4 Leaf) := by
  simp [delMin, delLeft, siftDown]

/-- `delMin` on the empty tree is empty. -/
example : delMin (Leaf : BinaryTree ℕ) = Leaf := by decide

/-- Sizes and heights on a small tree. -/
example : numNodes (Node Leaf 1
    (Node Leaf 2 Leaf)) = 2 := by decide

example : height (Node Leaf 1
    (Node Leaf 2 Leaf)) = 2 := by decide

/-- The `msetTree` of a small tree. -/
example : msetTree (Node Leaf 1
    (Node Leaf 2 Leaf)) = ({1, 2} : Multiset ℕ) := by
  decide

end Cslib.Algorithms.Lean.BraunTreeTests
