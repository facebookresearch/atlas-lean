/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PerfectHPackingMemNP

/-!
# Tests for the perfect H-packing verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.PerfectHPackingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PerfectHPacking

private def path : Edges := [(0, 1), (1, 2)]
private def triangle : Edges := [(1, 0), (1, 2), (2, 0)]
private def rows : List Row := [(0, 4, 0), (1, 4, 1), (2, 4, 2)]

-- The copy need not be induced; the orientation of the listed edge is immaterial.
example : verify 3 path (bitEncode (3, triangle), bitEncode (triangle, rows)) = true := by
  rw [verify_eq (bitDecode_bitEncode (3, triangle)) (bitDecode_bitEncode (triangle, rows))]
  decide

-- Interleaved blocks and a pattern with an isolated vertex.
example : check 4 path 8 [(0, 2), (2, 4), (1, 3), (3, 5)] [(0, 2), (2, 4), (1, 3), (3, 5)]
    [(0, 0, 0), (1, 1, 0), (2, 0, 1), (3, 1, 1),
     (4, 0, 2), (5, 1, 2), (6, 0, 3), (7, 1, 3)] = true := by decide

-- Missing edge, missing position, repeated vertex, and two incomplete blocks.
example : check 3 path 3 [(0, 1)] [(0, 1)] rows = false := by decide
example : check 3 path 3 triangle triangle [(0, 4, 0), (1, 4, 1), (2, 4, 1)] = false := by decide
example : check 3 path 3 triangle triangle [(0, 4, 0), (1, 4, 1), (1, 4, 2)] = false := by decide
example : check 3 path 3 triangle triangle [(0, 4, 0), (1, 4, 1), (2, 5, 2)] = false := by decide

-- Empty packing, reverse duplicate, and undecodable inputs.
example : check 3 path 0 [] [] [] = false := by decide
example : check 3 path 3 ((0, 1) :: triangle) ((0, 1) :: triangle) rows = false := by decide
example : verify 3 path ([true], bitEncode (triangle, rows)) = false := by decide
example : verify 3 path (bitEncode (3, triangle), [true]) = false := by decide

example (m : ℕ) (hs : List (ℕ × ℕ)) (hH : ValidPattern m hs) :
    perfectHPackingDec m hs ∈ Cslib.Complexity.NP := perfectHPacking_mem_NP m hs hH

end CSLibExtTest.Complexity.NPComplete.PerfectHPackingMemNP
