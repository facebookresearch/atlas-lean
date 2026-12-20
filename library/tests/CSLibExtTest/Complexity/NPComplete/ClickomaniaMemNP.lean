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

-- A certificate for clicking the bottom block of the column `[1, 1]`: indices `[0, 1]`, bound `2`,
-- and one move with its marks, parents, prefix counts and the empty board after it.
private def oneMove : List ℕ × ℕ × List ((ℕ × ℕ) × List (List ℕ) × List (List (ℕ × ℕ)) ×
    List (List ℕ) × List ℕ × List (List ℕ)) :=
  ([0, 1], 2, [((0, 0), [[1, 2]], [[(0, 0), (0, 0)]], [[0, 0, 0]], [0, 0], [])])

-- The verifier accepts it on the board `[[1, 1]]`.
example : verify (bitEncode ([[1, 1]] : Board), bitEncode oneMove) = true := by
  decide +kernel

-- On `[[1, 2]]` the two blocks have different colors, so the claimed group is invalid.
example : verify (bitEncode ([[1, 2]] : Board), bitEncode oneMove) = false := by
  decide +kernel

-- Marking the clicked block alone is rejected: its group also holds the block above it.
example : verify (bitEncode ([[1, 1]] : Board), bitEncode (([0, 1], 2,
    [((0, 0), [[1, 0]], [[(0, 0), (0, 0)]], [[0, 0, 1]], [0, 1], [[1]])]) :
    List ℕ × ℕ × List ((ℕ × ℕ) × List (List ℕ) × List (List (ℕ × ℕ)) × List (List ℕ) ×
      List ℕ × List (List ℕ)))) = false := by
  decide +kernel

-- Two linked moves on `[[1, 1, 1], [1, 2, 2]]`, the second one clicking `o₂`. Clicking the bottom
-- block of column `0` removes the four blocks of color `1`, so column `0` disappears and the two
-- blocks of color `2` fall, leaving `[[2, 2]]`; clicking its bottom block empties the board.
private def linkedMoves (o₂ : ℕ × ℕ) : List ℕ × ℕ × List ((ℕ × ℕ) × List (List ℕ) ×
    List (List (ℕ × ℕ)) × List (List ℕ) × List ℕ × List (List ℕ)) :=
  ([0, 1, 2], 3,
    [((0, 0), [[1, 2, 3], [2, 0, 0]], [[(0, 0), (0, 0), (0, 1)], [(0, 0), (0, 0), (0, 0)]],
        [[0, 0, 0, 0], [0, 0, 1, 2]], [0, 0, 1], [[2, 2]]),
      (o₂, [[1, 2]], [[(0, 0), (0, 0)]], [[0, 0, 0]], [0, 0], [])])

example : verify (bitEncode ([[1, 1, 1], [1, 2, 2]] : Board), bitEncode (linkedMoves (0, 0))) =
    true := by
  decide +kernel

-- The second click may not use column `1`, which the first move removed.
example : verify (bitEncode ([[1, 1, 1], [1, 2, 2]] : Board), bitEncode (linkedMoves (1, 0))) =
    false := by
  decide +kernel

-- Malformed certificates: an unterminated frame, and a decodable certificate with no move.
example : verify (bitEncode ([[1, 1]] : Board), [true]) = false := by
  decide +kernel

example : verify (bitEncode ([[1, 1]] : Board), bitEncode (([0, 1], 2, []) :
    List ℕ × ℕ × List ((ℕ × ℕ) × List (List ℕ) × List (List (ℕ × ℕ)) × List (List ℕ) ×
      List ℕ × List (List ℕ)))) = false := by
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
