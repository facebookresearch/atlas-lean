/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.YinYangMemNP

/-!
# Tests for the YIN-YANG verifier

Records are `(row, column, color, level)`, with color `1` for black and `2` for white.
-/

namespace CSLibExtTest.Complexity.NPComplete.YinYangMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.YinYang

-- One row: a black circle and a white circle.
private def pair := bitEncode ((2, [[1, 2]]) : YinYangInstance)

-- Two empty rows of three cells.
private def blank := bitEncode ((3, [[0, 0, 0], [0, 0, 0]]) : YinYangInstance)

private def witness (L : List (ℕ × ℕ × ℕ × ℕ)) := bitEncode L

example : checkRaw pair (witness [(0, 0, 1, 1), (0, 1, 2, 1)]) = true := by decide +kernel

-- The colors contradict the given circles.
example : checkRaw pair (witness [(0, 0, 2, 1), (0, 1, 1, 1)]) = false := by decide +kernel

-- The second cell has no record.
example : checkRaw pair (witness [(0, 0, 1, 1)]) = false := by decide +kernel

-- Two records of one cell disagree.
example : checkRaw pair (witness [(0, 0, 1, 1), (0, 1, 2, 1), (0, 1, 1, 1)]) = false := by
  decide +kernel

-- Black: the left column and the top middle cell; white: the right column and the bottom middle.
example : checkRaw blank (witness [(0, 0, 1, 1), (1, 0, 1, 2), (0, 1, 1, 2), (1, 1, 2, 2),
    (0, 2, 2, 2), (1, 2, 2, 1)]) = true := by decide +kernel

-- A black `2 × 2` square.
example : checkRaw blank (witness [(0, 0, 1, 1), (1, 0, 1, 2), (0, 1, 1, 2), (1, 1, 1, 3),
    (0, 2, 2, 2), (1, 2, 2, 1)]) = false := by decide +kernel

-- Two black cells of level one, so the black cells need not be connected.
example : checkRaw blank (witness [(0, 0, 1, 1), (1, 0, 1, 2), (0, 1, 2, 2), (1, 1, 2, 3),
    (0, 2, 1, 1), (1, 2, 2, 1)]) = false := by decide +kernel

-- A level that does not decrease towards the root.
example : checkRaw blank (witness [(0, 0, 1, 1), (1, 0, 1, 2), (0, 1, 1, 2), (1, 1, 2, 1),
    (0, 2, 2, 2), (1, 2, 2, 2)]) = false := by decide +kernel

example : checkRaw pair [true] = false := by decide +kernel

example : checkRaw [true] (witness [(0, 0, 1, 1), (0, 1, 2, 1)]) = false := by decide +kernel

example : yinYangDec ∈ Cslib.Complexity.NP := yinYang_mem_NP

end CSLibExtTest.Complexity.NPComplete.YinYangMemNP
