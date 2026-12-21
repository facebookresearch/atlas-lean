/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MatrixDominationHardness

/-!
# Tests for the reduction to matrix domination
-/

open MetaMathlibExt.Complexity.NPComplete.MatrixDomination

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec matrixDominationDec :=
  satDec_polyManyOneRed_matrixDomination

-- Even an empty graph gets a block with a positive budget. No endpoint is active.
example : WellFormed (target 1 []) ∧ MatrixDominationFeasible (target 1 []) := by
  refine ⟨by simp [WellFormed, target, table], feasible_of_color (f := fun _ => 0) ?_⟩
  intro e he
  simp at he

-- The edge (0, 1) links the two color-zero rows to different columns of the same star.
-- The corresponding pair of columns in the padding block has no such links.
example : cell [(0, 1)] 0 2 = true ∧ cell [(0, 1)] 11 5 = true ∧
    cell [(0, 1)] 5 2 = true ∧ cell [(0, 1)] 5 5 = true ∧
    cell [(0, 1)] 0 13 = false ∧ cell [(0, 1)] 11 16 = false := by decide

-- A loop makes the two endpoint constraints incompatible for every choice of color.
example : ¬ MatrixDominationFeasible (target 1 [(0, 0)]) := by
  intro h
  obtain ⟨f, hf⟩ := color_of_feasible (by decide) (by decide) h
  exact hf (0, 0) (by decide) rfl
