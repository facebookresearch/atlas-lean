/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MinimumAreaPolygonalizationMemNP

/-! # Tests of the minimum-area polygonalization verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization

open MetaMathlibExt.BitstringEncoding (bitDecode)
open QuadraticProgramming (RatCode)

private def run (ps : List PointCode) (a : RatCode) (w : List ℕ) : Bool :=
  check ((ps, a), w)

private def triangle : List PointCode := [((0, 1), (0, 0)), ((0, 0), (0, 0)), ((0, 1), (1, 0))]

-- The triangle has area 1/2 in either orientation.
example : run triangle ((1, 0), 2) [0, 1, 2] = true := by decide
example : run triangle ((1, 0), 2) [0, 2, 1] = true := by decide
example : run triangle ((1, 0), 3) [0, 1, 2] = false := by decide
example : run triangle ((1, 0), 0) [0, 1, 2] = false := by decide
example : run triangle ((1, 0), 2) [0, 1, 1] = false := by decide
example : run triangle ((1, 0), 2) [0, 1, 3] = false := by decide

private def collinear : List PointCode := [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((2, 0), (0, 0))]

-- Consecutive segments may be collinear, but may not fold back over each other.
example : run collinear ((1, 0), 1) [0, 1, 2] = false := by decide
example : run (collinear ++ [((2, 0), (1, 0)), ((0, 0), (1, 0))])
    ((2, 0), 1) [0, 1, 2, 3, 4] = true := by decide
example : run (collinear ++ [((2, 0), (1, 0)), ((0, 0), (1, 0))])
    ((2, 0), 1) [0, 2, 1, 3, 4] = false := by decide

-- The diagonals meet, even though the order passes the shoelace bound.
example : run [((0, 0), (0, 0)), ((1, 0), (1, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0))]
    ((1, 0), 1) [0, 1, 2, 3] = false := by decide

example : run (((1, 1), (0, 0)) :: triangle) ((1, 0), 2) [0, 1, 2, 3] = false := by decide

-- The instance and certificate decoders reject the truncated inputs.
example : minimumAreaPolygonalizationDec [true] = false := by rfl
example : bitDecode (α := List ℕ) [true] = none := by rfl

end MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization
