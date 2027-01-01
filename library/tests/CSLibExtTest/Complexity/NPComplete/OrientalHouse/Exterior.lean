/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Exterior

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

-- Slide around the main switch, but head north at the same position on a gate.
example : guide .three true (0, 225) = (1, 225) ∧ guide .three false (0, 225) = (0, 224) := by
  have h : Hole .three true (0, 225 - 1) := by
    refine ⟨rfl, (cores .three).head (by decide), List.head_mem _, ?_⟩
    unfold Box.Has
    decide
  simp only [guide, h, ite_true, show ¬ Hole .three false (0, 225 - 1) from fun e =>
    Bool.noConfusion e.1, ite_false]
  decide
