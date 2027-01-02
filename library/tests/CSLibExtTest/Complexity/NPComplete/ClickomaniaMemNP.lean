/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ClickomaniaMemNP

/-!
# Checks for the CLICKOMANIA verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.ClickomaniaMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Clickomania

-- The move that clicks the bottom block of the column `[1, 1]` accepts the board `[[1, 1]]`.
example : verify ([[1, 1]], [[(0, 0), (0, 1)]]) = true := by
  decide +kernel

-- On `[[1, 2]]` the two blocks have different colors, so the claimed group is invalid.
example : verify ([[1, 2]], [[(0, 0), (0, 1)]]) = false := by
  decide +kernel

-- Listing the clicked block alone is rejected: its group also holds the block above it.
example : verify ([[1, 1]], [[(0, 0)]]) = false := by
  decide +kernel

-- A group of one block cannot be clicked.
example : verify ([[1]], [[(0, 0)]]) = false := by
  decide +kernel

-- Every block of a group after the first is adjacent to an earlier one.
example : verify ([[1, 1, 1]], [[(0, 0), (0, 1), (0, 2)]]) = true := by
  decide +kernel

example : verify ([[1, 1, 1]], [[(0, 0), (0, 2), (0, 1)]]) = false := by
  decide +kernel

-- The board must be a full rectangle.
example : verify ([[1, 1], [1]], [[(0, 0), (0, 1), (1, 0)]]) = false := by
  decide +kernel

-- Two linked moves on `[[1, 1, 1], [1, 2, 2]]`, the second one clicking `o₂`. Clicking the bottom
-- block of column `0` removes the four blocks of color `1`, so column `0` disappears and the two
-- blocks of color `2` fall, leaving `[[2, 2]]`; clicking its bottom block empties the board.
private def linkedMoves (o₂ : ℕ × ℕ) : List (List (ℕ × ℕ)) :=
  [[(0, 0), (0, 1), (0, 2), (1, 0)], [o₂, (0, 1)]]

example : play [[1, 1, 1], [1, 2, 2]] [(0, 0), (0, 1), (0, 2), (1, 0)] = [[2, 2]] := by
  decide +kernel

example : verify ([[1, 1, 1], [1, 2, 2]], linkedMoves (0, 0)) = true := by
  decide +kernel

-- The second click may not use column `1`, which the first move removed.
example : verify ([[1, 1, 1], [1, 2, 2]], linkedMoves (1, 0)) = false := by
  decide +kernel

-- A certificate with no move is rejected.
example : verify ([[1, 1]], []) = false := by
  decide +kernel

-- The verifier accepts no witness for a string that encodes no board.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ y : List Bool, y.length ≤ p.eval 1 → R ([true], y) = false := by
  obtain ⟨p, R, hr, h⟩ := clickomania_mem_NP
  refine ⟨p, R, hr, fun y hy => Bool.eq_false_iff.mpr fun hv => ?_⟩
  have ha := (h [true]).mpr ⟨y, hy, hv⟩
  have hd : bitDecode (α := Board) [true] = none := rfl
  simp [clickomaniaDec, hd] at ha

end CSLibExtTest.Complexity.NPComplete.ClickomaniaMemNP
