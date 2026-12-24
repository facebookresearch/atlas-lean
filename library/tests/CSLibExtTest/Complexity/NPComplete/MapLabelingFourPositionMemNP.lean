/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MapLabelingFourPositionMemNP

/-!
# Tests for MAP LABELING WITH FOUR POSITIONS in NP

The membership theorem in its stated form; the separation test on two points; and the verifier,
evaluated by the kernel on encoded instances and corner lists. The instances have two points: the
points `0` and `1` on the first axis with labels of side `2`, accepted with the corners `(1, 0)` and
`(0, 0)` and rejected with the corners swapped; the same instance with `p = 2` written as the
noncanonical numeral `[false]`; a point listed twice; and two different frames of the same integer
point `1`, as `2 - 1` and `1 - 0`, which opposite corners would otherwise separate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MapLabelingFourPosition

open MetaMathlibExt.BitstringEncoding (bitEncode delimit)

/-- The theorem as stated. -/
example : mapLabelingFourPositionDec ∈ Cslib.Complexity.NP := mapLabelingFourPosition_mem_NP

/-- Points `0` and `1` with corners `1` and `0` and side `2`: `|1 · (0 - 1) - 2 · (1 - 0)| = 3`. -/
example : apart 2 1 0 0 1 1 0 0 = true := by decide

/-- With the corners swapped, `|1 · (0 - 1) - 2 · (0 - 1)| = 1 < 2`: the labels overlap. -/
example : apart 2 1 0 0 0 1 0 1 = false := by decide

/-- The points `(0, 0)` and `(1, 0)`, with labels of side `2`. -/
private def nearPair : MapLabelingFourPositionInstance := ([((0, 0), (0, 0)), ((1, 0), (0, 0))], 2, 1)

/-- The corners `(1, 0)` and `(0, 0)` separate the two labels along the first axis. -/
example : verify (bitEncode nearPair, bitEncode [(1, 0), (0, 0)]) = true := by decide +kernel

/-- The corners `(0, 0)` and `(1, 0)` make the labels overlap on both axes. -/
example : verify (bitEncode nearPair, bitEncode [(0, 0), (1, 0)]) = false := by decide +kernel

/-- The instance `nearPair` with `p = 2` written as the noncanonical numeral `[false]`. -/
private def nearPairRaw : List Bool :=
  delimit (bitEncode nearPair.1) ++ (delimit [false] ++ bitEncode nearPair.2.2)

example : verify (nearPairRaw, bitEncode [(1, 0), (0, 0)]) = true := by decide +kernel

/-- A point listed twice is rejected, even with opposite corners. -/
example : verify (bitEncode (([((3, 0), (0, 5)), ((3, 0), (0, 5))], 1, 1) :
    MapLabelingFourPositionInstance), bitEncode [(0, 0), (1, 1)]) = false := by decide +kernel

/-- The integer point `(1, 0)` written as `(2 - 1, 0)` and as `(1 - 0, 0)`: the frames differ, the
points do not, and the instance is rejected although opposite corners separate the labels. -/
example : verify (bitEncode (([((2, 1), (0, 0)), ((1, 0), (0, 0))], 1, 1) :
    MapLabelingFourPositionInstance), bitEncode [(0, 0), (1, 1)]) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.MapLabelingFourPosition
