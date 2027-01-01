/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FloodItMemNP

/-!
# Tests for the FLOOD-IT verifier

The bottom right tile in this example needs a parent in its own layer. A depth tie would
leave it with no earlier neighbour. The binary time can be much larger than the board.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FloodIt

private def sample (t d : ℕ) : List Entry :=
  [(0, 0, 0, 0, 0), (0, 1, 1, t, 1), (1, 0, 1, t, 1), (1, 1, 1, t, d)]

example : check 3 ((2, [0, 1, 1, 1], 2^100), sample (2^100) 2) = true := by decide

-- No parent at a smaller depth, and no direct edge from the origin.
example : check 3 ((2, [0, 1, 1, 1], 1), sample 1 1) = false := by decide

-- Two different colors cannot enter the flooded region simultaneously.
example : check 3 ((2, [0, 1, 1, 1], 1), sample 0 2) = false := by decide

-- A time above the move limit and a premature row break both fail.
example : check 3 ((2, [0, 1, 1, 1], 0), sample 1 2) = false := by decide
example : check 3 ((2, [0, 1, 1, 1], 1),
    [(0, 0, 0, 0, 0), (1, 0, 1, 1, 1), (0, 1, 1, 1, 1), (1, 1, 1, 1, 2)]) = false := by decide

-- A valid first row is not a square board, and the side length must be positive.
example : check 3 ((2, [0, 1], 1), (sample 1 2).take 2) = false := by decide
example : check 3 ((0, [], 0), []) = false := by decide

-- The single tile needs no moves, but its recorded color must match the board.
example : check 3 ((1, [0], 0), [(0, 0, 0, 0, 0)]) = true := by decide
example : check 3 ((1, [1], 0), [(0, 0, 0, 0, 0)]) = false := by decide

example : floodItDec 3 ∈ Cslib.Complexity.NP := floodIt_mem_NP 3

end MetaMathlibExt.Complexity.NPComplete.FloodIt
