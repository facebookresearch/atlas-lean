/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PackingSquaresIntoSquareMemNP

open MetaMathlibExt.BitstringEncoding (bitEncode delimit)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame afterFrame)

namespace MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare

example : packingSquaresIntoSquareDec ∈ Cslib.Complexity.NP := packingSquaresIntoSquare_mem_NP

private def test (i : PackingSquaresIntoSquareInstance) (ps : List (ℕ × ℕ)) :=
  verify (bitEncode i, bitEncode ps)

-- Shared edges are allowed. List order need not be spatial order.
example : test ([1, 1], 2) [(1, 0), (0, 0)] = true := by decide
example : test ([1, 1], 2) [(0, 0), (0, 1)] = true := by decide
example : test ([2, 2], 3) [(0, 0), (1, 1)] = false := by decide
example : test ([1, 1], 2) [(0, 0), (0, 0)] = false := by decide
example : test ([1], 2) [(0, 2)] = false := by decide
example : test ([1], 2) [] = false := by decide
example : test ([], 1) [] = true := by decide
example : test ([], 0) [] = false := by decide
example : test ([0], 1) [(0, 0)] = false := by decide
example : verify ([true], []) = false := by decide
example : verify (bitEncode (([1], 1) : PackingSquaresIntoSquareInstance), [true]) = false := by
  decide

-- A noncanonical binary bound decoding to 2 still admits a square of side 2.
example : verify (delimit (bitEncode ([2] : List ℕ)) ++ [false],
    bitEncode ([(0, 0)] : List (ℕ × ℕ))) = true := by decide

-- Two distinct payloads both encoding the corner (2, 0) must not bypass separation.
example : verify (bitEncode (([1, 1], 3) : PackingSquaresIntoSquareInstance),
    delimit (delimit [false]) ++ delimit (delimit [false, true])) = false := by decide

-- Unequal dimensions and bounds exercise both projections of the rectangle verifier.
example : StripPacking.placementCheck firstFrame afterFrame (bitEncode 3) (bitEncode 2)
    (bitEncode ([(2, 2), (1, 2)] : List (ℕ × ℕ)))
    (bitEncode ([(0, 0), (2, 0)] : List (ℕ × ℕ))) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare
