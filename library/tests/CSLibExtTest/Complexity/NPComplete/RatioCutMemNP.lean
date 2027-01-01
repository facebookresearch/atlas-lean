/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.RatioCutMemNP

/-!
# Tests for the RATIO-CUT verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.RatioCutMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RatioCut

example : ratioCutDec ∈ Cslib.Complexity.NP := ratioCut_mem_NP

private def triangle (k : ℕ) := bitEncode ((3, [(0, 1, 4), (2, 0, 5), (1, 2, 10)],
  [(0, 1, 1), (0, 1, 2), (1, 2, 20)], k) : RatioCutInstance)

private def side (L : List ℕ) := bitEncode L

-- The side {0} cuts capacity 9 and demand 3, counting both copies of the commodity.
example : verify (triangle 3, side [0, 0]) = true := by decide +kernel
example : verify (triangle 2, side [0]) = false := by decide +kernel

-- No crossing demand, or a label outside the graph.
example : verify (triangle 3, side [0, 1, 2]) = false := by decide +kernel
example : verify (triangle 3, side [0, 3]) = false := by decide +kernel

-- An unordered edge cannot be repeated, even with another capacity and orientation.
example : verify (bitEncode ((2, [(0, 1, 2), (1, 0, 3)], [(1, 0, 5)], 1) : RatioCutInstance),
    side [0]) = false := by decide +kernel

-- Noncanonical binary payload [false] for the vertex count 2.
example : verify (delimit [false] ++ bitEncode (([], [(0, 1, 1)], 1) :
    List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × ℕ), side [1]) = true := by decide +kernel

example : verify ([true], side [0]) = false := by decide +kernel
example : verify (triangle 3, [true]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.RatioCutMemNP
