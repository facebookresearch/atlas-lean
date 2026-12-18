/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.StaticCosts

/-! # Static costs with a charged reshaping walk -/

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

private theorem three_keys (key : Fin 3) : key = 0 ∨ key = 1 ∨ key = 2 := by
  omega

private def chain : Tree 3 where
  tree := .node 2 (.node 1 (.node 0 .nil .nil) .nil) .nil
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full key := by rcases three_keys key with rfl | rfl | rfl <;> simp

private def balanced : Tree 3 where
  tree := .node 1 (.node 0 .nil .nil) (.node 2 .nil .nil)
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full key := by rcases three_keys key with rfl | rfl | rfl <;> simp

private def chainRoot : Cursor 3 := ⟨2, .node 1 (.node 0 .nil .nil) .nil, .nil, []⟩
private def balancedRoot : Cursor 3 := ⟨1, .node 0 .nil .nil, .node 2 .nil .nil, []⟩
private def smallest : Cursor 3 := ⟨0, .nil, .nil, [.left 1 (.node 2 .nil .nil)]⟩

private theorem reshape : ReshapesWithin chain balanced 2 :=
  ⟨chainRoot, balancedRoot, [.left, .rotate], [2, 1, 1], rfl, rfl, rfl, rfl,
    .cons .left (.cons .rotateLeftChild (.nil _)), by decide⟩

-- Both reshaping operations are in the first request, followed by the walk to 0.
-- The second request starts at the new root, although the first ended at the left leaf.
example : Serves chain [0, 1] [[.left, .rotate, .left], []] balanced 5 := by
  refine ⟨balanced, 1, ?_, ⟨balanced, 0, ?_, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨chainRoot, smallest, [2, 1, 1, 0], rfl, rfl,
      .cons .left (.cons .rotateLeftChild (.cons .left (.nil _))), by simp, rfl⟩
  · exact ⟨balancedRoot, balancedRoot, [1], rfl, rfl, .nil _, by simp, rfl⟩

example (cost : ℕ) (minimum : IsOfflineMinimum chain [0, 2, 1] cost) : 3 ≤ cost ∧ cost ≤ 8 := by
  constructor
  · obtain ⟨_, _, legal⟩ := minimum.1
    exact legal.length_le_cost
  · exact minimum.le_of_reshapesWithin reshape

example : ¬ IsOfflineMinimum chain [] 2 := by
  rw [isOfflineMinimum_nil_iff]
  decide

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
