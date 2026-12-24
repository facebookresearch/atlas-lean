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

open BitstringEncoding

private def test (i : Inst) (w : Cert) := verify (bitEncode i, bitEncode w)

private def rows : List Row := [(0, (1, 1), (2, 2)), (1, (2, 2), (2, 2))]

-- A point on the boundary is an intersection. The last column has room for two isolates.
example : test (4, [(1, 0)], 3, 2) (rows, [((3, 1), (3, 2))], [2], 2) = true := by
  simp only [test, verify, bitDecode_bitEncode]; decide

example : test (5, [(1, 0)], 3, 2) (rows, [((3, 1), (3, 2))], [2], 2) = false := by
  simp only [test, verify, bitDecode_bitEncode]; decide

-- No repeated rectangle, even on adjacent vertices.
example : test (2, [(0, 1)], 1, 1)
    ([(0, (1, 1), (1, 1)), (1, (1, 1), (1, 1))], [], [], 2) = false := by
  simp only [test, verify, bitDecode_bitEncode]; decide

-- Inflating an area, double-counting a point and using an occupied point are all invalid.
example : test (3, [], 2, 1) ([], [((1, 1), (2, 1))], [3], 0) = false := by
  simp only [test, verify, bitDecode_bitEncode]; decide

example : test (3, [], 2, 1) ([], [((1, 1), (2, 1)), ((2, 1), (2, 1))], [2, 1], 0) = false := by
  simp only [test, verify, bitDecode_bitEncode]; decide

example : test (3, [(0, 1)], 2, 2) (rows, [((1, 2), (1, 2))], [1], 2) = false := by
  simp only [test, verify, bitDecode_bitEncode]; decide

example : test (2 ^ 64, [], 2 ^ 32, 2 ^ 32)
    ([], [((1, 1), (2 ^ 32, 2 ^ 32))], [2 ^ 64], 0) = true := by
  simp only [test, verify, bitDecode_bitEncode]; decide

example : test (2, [(0, 1), (1, 0)], 2, 2) (rows, [], [], 2) = false := by
  simp only [test, verify, bitDecode_bitEncode]; decide

example : verify ([true], []) = false := by decide
example : verify (bitEncode ((0, [], 1, 1) : Inst), [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForRectanglesOnAGrid
