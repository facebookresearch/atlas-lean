/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.PreferredChildInterleave

/-! # Preferred-child interleave fixtures -/

namespace Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths

open AccessModel

private def reference : AccessModel.Tree 3 where
  tree := .node 1 (.node 0 .nil .nil) (.node 2 .nil .nil)
  positive := by decide
  ordered := by simp only [Ordered, All]; decide
  full key := by
    have hk : key = 0 ∨ key = 1 ∨ key = 2 := by omega
    rcases hk with rfl | rfl | rfl <;> simp

-- A request to the root counts on the left; a repeated right request is not a switch.
example : ([[], [1], [1, 2], [1, 2, 2], [1, 2, 2, 1]] : List (List (Fin 3))).map
    (fun history => preferredChild reference.tree history []) =
    [none, some [false], some [true], some [true], some [false]] := by
  classical
  have h1 : (1 : Fin 3) ∈ subtreeKeys reference.tree [] := ⟨[], rfl⟩
  have h2 : (2 : Fin 3) ∈ subtreeKeys reference.tree [] := ⟨[true], rfl⟩
  have hl : (1 : Fin 3) ∈ leftRegion reference.tree [] := Or.inl rfl
  have hr : (2 : Fin 3) ∉ leftRegion reference.tree [] := by
    rintro (h | ⟨suffix, h⟩)
    · have he : (1 : Fin 3) = 2 := Option.some.inj h
      omega
    · cases suffix with
      | nil =>
        have he : (0 : Fin 3) = 2 := Option.some.inj h
        omega
      | cons d suffix =>
        cases d <;> simp [reference, addressIndex, BinaryTree.get] at h
  have hleft : (reference.tree.get (addressIndex [false])).isSome = true := rfl
  have hright : (reference.tree.get (addressIndex [true])).isSome = true := rfl
  simp [preferredChild, mostRecent, h1, h2, hl, hr, hleft, hright]

example (history : List (Fin 3)) : preferredChild reference.tree history [true] = none := by
  classical
  simp [preferredChild, reference, addressIndex, BinaryTree.get]

example : (interleave_bound reference).1 [] = 0 := by decide

example : (interleave_bound reference).1 [1, 2, 2, 1] = 2 := by decide

end Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths
