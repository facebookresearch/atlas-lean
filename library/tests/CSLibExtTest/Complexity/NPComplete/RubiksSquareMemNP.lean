/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RubiksSquareMemNP

/-!
# Tests for the RUBIK'S SQUARE verifier

A certificate holds flips that turn the configuration into a placement of the solved puzzle, flips
that turn it into some solved puzzle, and the colours of that solved puzzle. In a flip, `false`
marks a row and `true` a column.
-/

namespace CSLibExtTest.Complexity.NPComplete.RubiksSquareMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RubiksSquare

private def witness (l₁ l₂ : List (Bool × ℕ)) (k : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := bitEncode (l₁, l₂, k)

/-! ### One flip on the `2 × 2` puzzle -/

-- The solved puzzle after a flip of column `0`, with move budget `k`.
private def column (k : ℕ) := bitEncode ((2, [[1, 0], [1, 0]], [[0, 1], [0, 1]], [2, 2], [3, 3],
  [5, 4], [4, 5], k) : RubiksSquareInstance)

example : verify (column 1, witness [(true, 0)] [(true, 0)] (0, 1, 2, 3, 4, 5)) = true := by
  decide +kernel

-- A flip of the other column solves the puzzle upside down.
example : verify (column 1, witness [(true, 0)] [(true, 1)] (1, 0, 2, 3, 5, 4)) = true := by
  decide +kernel

-- One flip exceeds the budget.
example : verify (column 0, witness [(true, 0)] [(true, 0)] (0, 1, 2, 3, 4, 5)) = false := by
  decide +kernel

-- The first list leads to the solved puzzle upside down, which `solvedPlacements 2` does not list.
example : verify (column 1, witness [(true, 1)] [(true, 0)] (0, 1, 2, 3, 4, 5)) = false := by
  decide +kernel

-- The second list solves the puzzle, but not with these colours.
example : verify (column 1, witness [(true, 0)] [(true, 1)] (0, 1, 2, 3, 4, 5)) = false := by
  decide +kernel

-- There is no column `2`.
example : verify (column 1, witness [(true, 0), (true, 2)] [(true, 0)] (0, 1, 2, 3, 4, 5)) =
    false := by decide +kernel

/-! ### Two flips that share a cubie -/

-- The solved puzzle after a flip of row `0` and then of column `0`, with move budget `2`.
private def corner := bitEncode ((2, [[1, 1], [0, 0]], [[0, 0], [1, 1]], [3, 2], [3, 2], [5, 4],
  [4, 5], 2) : RubiksSquareInstance)

example : verify (corner, witness [(true, 0), (false, 0)] [(true, 0), (false, 0)]
    (0, 1, 2, 3, 4, 5)) = true := by decide +kernel

-- The same flips in the other order do not solve the puzzle.
example : verify (corner, witness [(false, 0), (true, 0)] [(true, 0), (false, 0)]
    (0, 1, 2, 3, 4, 5)) = false := by decide +kernel

/-! ### Boundary and middle rows and columns of the `3 × 3` puzzle -/

-- The second placement after flips of column `1`, row `2` and column `0`, with move budget `3`.
example : verify (bitEncode ((3, [[0, 1, 0], [1, 1, 0], [1, 0, 1]], [[1, 0, 1], [0, 0, 1],
    [0, 1, 0]], [5, 5, 4], [5, 4, 4], [3, 3, 2], [2, 2, 3], 3) : RubiksSquareInstance),
    witness [(true, 0), (false, 2), (true, 1)] [(true, 0), (false, 2), (true, 1)]
      (0, 1, 5, 4, 2, 3)) = true := by decide +kernel

/-! ### The single cube -/

-- The colours `4` and `5` are on top and bottom, which only the case `n = 1` allows.
example : verify (bitEncode ((1, [[4]], [[5]], [2], [3], [1], [0], 0) : RubiksSquareInstance),
    witness [] [] (4, 5, 2, 3, 1, 0)) = true := by decide +kernel

-- The mirror image of the solved cube is not one of its placements.
example : verify (bitEncode ((1, [[1]], [[0]], [2], [3], [4], [5], 0) : RubiksSquareInstance),
    witness [] [] (1, 0, 2, 3, 4, 5)) = false := by decide +kernel

/-! ### Malformed instances and certificates -/

-- A face array of the wrong shape, and a colour that is not below `6`.
example : verify (bitEncode ((1, [[]], [[1]], [2], [3], [4], [5], 0) : RubiksSquareInstance),
    witness [] [] (0, 1, 2, 3, 4, 5)) = false := by decide +kernel

example : verify (bitEncode ((1, [[6]], [[1]], [2], [3], [4], [5], 0) : RubiksSquareInstance),
    witness [] [] (6, 1, 2, 3, 4, 5)) = false := by decide +kernel

-- There is no empty puzzle.
example : verify (bitEncode ((0, [], [], [], [], [], [], 0) : RubiksSquareInstance),
    witness [] [] (0, 1, 2, 3, 4, 5)) = false := by decide +kernel

example : distinct (0, 1, 2, 3, 4, 4) = false := by decide

-- Bit strings that do not decode.
example : verify ([true], witness [] [] (0, 1, 2, 3, 4, 5)) = false := by decide +kernel

example : verify (column 1, [true]) = false := by decide +kernel

example : rubiksSquareDec ∈ Cslib.Complexity.NP := rubiksSquare_mem_NP

end CSLibExtTest.Complexity.NPComplete.RubiksSquareMemNP
