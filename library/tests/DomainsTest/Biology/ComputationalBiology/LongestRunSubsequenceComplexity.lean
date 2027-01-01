/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.ComputationalBiology.LongestRunSubsequenceComplexity

/-! # Checks for the complexity of longest run subsequence -/

namespace WantedExt.Biology.ComputationalBiology.LongestRunSubsequenceWanted

open Cslib.Bioinformatics.LongestRunSubsequence

-- The NP-hardness half, through an ordinary use of the theorem.
example : Cslib.Complexity.NPHard lrsDec := lrsDec_npHard_and_fpt.1

-- The padded decider: `aba` has a run subsequence of length 2 but none of length 3; its two
-- distinct symbols give the padding `2 ^ 2 = 4`.
example : padded (([1, 2, 1], 2), List.replicate 4 true) = true := by decide
example : padded (([1, 2, 1], 3), List.replicate 4 true) = false := by decide

-- `abab` has run subsequences of length 3 (`aab`, `abb`) but none of length 4.
example : padded (([1, 2, 1, 2], 3), List.replicate 4 true) = true := by decide
example : padded (([1, 2, 1, 2], 4), List.replicate 4 true) = false := by decide

-- The empty string has only the run subsequence of length 0, with padding `0 ^ 0 = 1`.
example : padded (([], 0), [true]) = true := by decide
example : padded (([], 1), [true]) = false := by decide

-- Literal occurrences of dense CNF encodings: `10 00` is the clause `x_0`, and `11 01 10 00` the
-- clause `¬x_0 ∨ x_2`.
example : lits [true, false, false, false] 0 0 = [(0, 0, true)] := by decide
example : nclauses [true, false, false, false] = 1 := by decide
example : lits [true, true, false, true, true, false, false, false] 0 0 =
    [(0, 0, false), (0, 2, true)] := by decide

-- Malformed input: an unterminated clause and a dangling bit count no clause.
example : nclauses [true, true] = 0 := by decide
example : nclauses [true, false, false, false, true] = 1 := by decide
example : nclauses [true] = 0 := by decide

-- The empty formula gives the empty string and the length 0.
example : gadgetS (lits [] 0 0) 0 (nclauses []) = [] := by decide
example : gadgetK 0 (nclauses []) = 0 := by decide

end WantedExt.Biology.ComputationalBiology.LongestRunSubsequenceWanted
