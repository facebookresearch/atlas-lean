/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ClosestStringMemNP

/-!
# Tests for CLOSEST STRING membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.ClosestStringMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ClosestString

example : closestStringDec ∈ Cslib.Complexity.NP := closestString_mem_NP

private def input (rows : List (List Bool)) (d : ℕ) := bitEncode (rows, d)

-- Only the empty center has the prescribed length for an empty family.
example : verify (input [] 0, []) = true := by decide
example : verify (input [] 0, [false]) = false := by decide
example : verify (input [[], []] 0, []) = true := by decide

-- The center need not occur in the input. Both rows are exactly at the bound.
example : verify (input [[false, false], [true, true]] 1, [true, false]) = true := by decide
example : verify (input [[false, false], [true, true]] 0, [true, false]) = false := by decide
example : verify (input [[false, false], [true, true]] 1, [false, false]) = false := by decide

-- Truncating a zip must not hide a length mismatch, even with a large bound.
example : verify (input [[true], [true, true]] 3, [true]) = false := by decide
example : verify (input [[true]] 3, [true, false]) = false := by decide

-- A noncanonical binary bound of two still permits two mismatches.
example : verify (delimit (bitEncode [[true, true]]) ++ [false], [false, false]) = true := by
  decide

-- Missing pair delimiter, then a framed row with a missing Boolean payload.
example : verify ([], []) = false := by decide
example : verify (delimit (delimit (delimit [])), [false]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.ClosestStringMemNP
