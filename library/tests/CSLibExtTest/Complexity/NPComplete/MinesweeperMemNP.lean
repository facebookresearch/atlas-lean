/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinesweeperMemNP

/-!
# Tests for the Minesweeper verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.Minesweeper

open MetaMathlibExt.BitstringEncoding

-- One mine can serve two clues. Listing it twice still counts it once at each clue.
example : verify (bitEncode ((1, 3, [(0, 0, 1), (0, 2, 1)]) : MinesweeperInstance),
    bitEncode ([(0, 1), (0, 1)] : List Cell)) = true := by
  decide

-- Two copies cannot satisfy a clue of two.
example : verify (bitEncode ((2, 2, [(0, 0, 2)]) : MinesweeperInstance),
    bitEncode ([(1, 1), (1, 1)] : List Cell)) = false := by
  decide

-- A clue cannot itself be mined, even when its neighbour count is correct.
example : verify (bitEncode ((1, 1, [(0, 0, 0)]) : MinesweeperInstance),
    bitEncode ([(0, 0)] : List Cell)) = false := by
  decide

-- An out-of-bounds mine must not supply a missing neighbour at the edge.
example : verify (bitEncode ((1, 1, [(0, 0, 1)]) : MinesweeperInstance),
    bitEncode ([(0, 1)] : List Cell)) = false := by
  decide

-- The empty board has a consistent empty placement.
example : verify (bitEncode ((0, 0, []) : MinesweeperInstance), []) = true := by decide

-- The row bound is two, encoded without its final high bit.
example : verify (delimit [false] ++ (delimit [true] ++ bitEncode ([(1, 0, 1)] : List Clue)),
    bitEncode ([(0, 0)] : List Cell)) = true := by
  decide

example : verify ([true], []) = false := by decide

example : minesweeperDec ∈ Cslib.Complexity.NP := minesweeper_mem_NP

end MetaMathlibExt.Complexity.NPComplete.Minesweeper
