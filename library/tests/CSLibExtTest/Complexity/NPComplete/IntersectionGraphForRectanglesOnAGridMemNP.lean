/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGridMemNP

/-! # Tests of certificates for rectangle intersection graphs on a grid -/

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGrid

private def rows : List Row := [(0, (1, 1), (2, 2)), (1, (2, 2), (2, 2))]

-- A point on the boundary is an intersection. The last column has room for two isolates.
example : Accept (4, [(1, 0)], 3, 2) (rows, [((3, 1), (3, 2))]) := by decide

example : ¬ Accept (5, [(1, 0)], 3, 2) (rows, [((3, 1), (3, 2))]) := by decide

-- No repeated rectangle, even on adjacent vertices.
example : ¬ Accept (2, [(0, 1)], 1, 1) ([(0, (1, 1), (1, 1)), (1, (1, 1), (1, 1))], []) := by
  decide

-- Too few reserved points, double-counting a point and using an occupied point are all invalid.
example : ¬ Accept (3, [], 2, 1) ([], [((1, 1), (2, 1))]) := by decide

example : ¬ Accept (3, [], 2, 1) ([], [((1, 1), (2, 1)), ((2, 1), (2, 1))]) := by decide

example : ¬ Accept (3, [(0, 1)], 2, 2) (rows, [((1, 2), (1, 2))]) := by decide

example : Accept (2 ^ 64, [], 2 ^ 32, 2 ^ 32) ([], [((1, 1), (2 ^ 32, 2 ^ 32))]) := by decide

example : ¬ Accept (2, [(0, 1), (1, 0)], 2, 2) (rows, []) := by decide

-- The bit string `1` encodes no instance.
example : intersectionGraphForRectanglesOnAGridDec [true] = false := by
  have h : BitstringEncoding.bitDecode (α := Inst) [true] = none := rfl
  simp [intersectionGraphForRectanglesOnAGridDec, h]

example : intersectionGraphForRectanglesOnAGridDec ∈ Cslib.Complexity.NP :=
  intersectionGraphForRectanglesOnAGrid_mem_NP

end MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGrid
