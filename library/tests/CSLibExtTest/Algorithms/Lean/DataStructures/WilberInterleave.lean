/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.WilberInterleave

/-! # Fixtures for Wilber's interleave bound -/

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

private theorem four_keys (key : Fin 4) : key = 0 ∨ key = 1 ∨ key = 2 ∨ key = 3 := by
  omega

-- Root 1, with left child 0 and right child 3, whose left child is 2.
private def reference : Tree 4 where
  tree := .node 1 (.node 0 .nil .nil) (.node 3 (.node 2 .nil .nil) .nil)
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full key := by rcases four_keys key with rfl | rfl | rfl | rfl <;> simp

-- At the root, a request to the root itself is labelled left, like the left subtree.
example : interleaveLabels reference.tree [0, 3, 2, 1] = [false, true, true, false] := by
  decide

-- At node 3, only the requests to 3 and 2 remain, and both are labelled left.
example : interleaveLabels (.node 3 (.node 2 .nil .nil) .nil : BinaryTree (Fin 4))
    [0, 3, 2, 1] = [false, false] := by
  decide

example : interleaveAlternations reference.tree [0, 3, 2, 1] = 2 := by decide

-- Repeated requests are kept: the root sees left, right, right, left, left.
example : interleaveAlternations reference.tree [0, 3, 3, 0, 1] = 2 := by decide

-- Only the root alternates; nodes 0, 3 and 2 see constant labels.
example : (interleave_bound reference).1 [0, 3, 2, 1] = 2 := by decide

-- The root sees right, left, right, left: three alternations. Node 3 sees 2 then 3, both
-- labelled left, and node 0 sees two requests to itself.
example : (interleave_bound reference).1 [2, 0, 3, 0] = 3 := by decide

example : (interleave_bound reference).1 [] = 0 := by decide

-- Root 1, with left child 0 and right child 2, whose right child is 3.
private def rightSpine : Tree 4 where
  tree := .node 1 (.node 0 .nil .nil) (.node 2 .nil (.node 3 .nil .nil))
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full key := by rcases four_keys key with rfl | rfl | rfl | rfl <;> simp

-- Root 3, whose left child 1 has children 0 and 2.
private def leftHeavy : Tree 4 where
  tree := .node 3 (.node 1 (.node 0 .nil .nil) (.node 2 .nil .nil)) .nil
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full key := by rcases four_keys key with rfl | rfl | rfl | rfl <;> simp

private def requests : List (Fin 4) := [0, 2, 1, 3, 3, 2, 0, 3]

-- At node 2 of `rightSpine`, requests to 2 itself are labelled left.
example : interleaveLabels (.node 2 .nil (.node 3 .nil .nil) : BinaryTree (Fin 4)) requests =
    [false, true, true, false, true] := by
  decide

-- The bound depends on the reference tree: the same requests give 8 and 4.
example : (interleave_bound rightSpine).1 requests = 8 := by decide

example : (interleave_bound leftHeavy).1 requests = 4 := by decide

example : interleaveLabels (.nil : BinaryTree (Fin 4)) requests = [] := by decide

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
