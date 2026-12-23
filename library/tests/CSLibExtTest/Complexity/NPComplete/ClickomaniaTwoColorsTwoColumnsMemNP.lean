/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumnsMemNP

/-!
# Tests for `CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumnsMemNP`

The restriction check runs on real encodings: a board with at most two columns and at most two
colors passes it, and a third column or a third color fails it, wherever the third color sits.
The reduction keeps a board that passes and sends one that fails to the encoded empty board.
Colors are numbers written in binary, so a color of a million costs a few bits. A ragged board and
a bit string that decodes to no board can pass the check too; both problems reject them.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns

open MetaMathlibExt.BitstringEncoding Clickomania

/-- Two columns and two colors. -/
example : restrictedRaw (bitEncode ([[0, 1], [1, 0]] : Board)) = true := by decide +kernel

/-- One column, two colors, the first block of the larger color. -/
example : restrictedRaw (bitEncode ([[7, 3, 7]] : Board)) = true := by decide +kernel

/-- Three colors in one column. -/
example : restrictedRaw (bitEncode ([[0, 1, 2]] : Board)) = false := by decide +kernel

/-- Three colors, the two other than the first block's in different columns. -/
example : restrictedRaw (bitEncode ([[5, 2], [5, 3]] : Board)) = false := by decide +kernel

/-- Three colors, the two other than the first block's both in the second column. -/
example : restrictedRaw (bitEncode ([[5, 5], [2, 3]] : Board)) = false := by decide +kernel

/-- Three columns of one color. -/
example : restrictedRaw (bitEncode ([[0], [0], [0]] : Board)) = false := by decide +kernel

/-- Colors in binary: a million and three. -/
example : restrictedRaw (bitEncode ([[1000000, 3], [3, 1000000]] : Board)) = true := by
  decide +kernel

/-- The reduction keeps a board that passes the check. -/
example : reduce (bitEncode ([[0, 1], [1, 0]] : Board)) = bitEncode ([[0, 1], [1, 0]] : Board) := by
  decide +kernel

/-- The reduction sends a board with three colors to the encoded empty board. -/
example : reduce (bitEncode ([[0, 1, 2]] : Board)) = bitEncode ([] : Board) := by decide +kernel

/-- A ragged board with two columns and two colors passes the check. -/
example : restrictedRaw (bitEncode ([[0, 1], [1]] : Board)) = true := by decide +kernel

/-- A bit string that decodes to no board passes the check, and the reduction keeps it. -/
example : reduce [true] = [true] := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns
