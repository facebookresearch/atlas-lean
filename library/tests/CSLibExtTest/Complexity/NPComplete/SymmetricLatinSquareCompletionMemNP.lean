/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SymmetricLatinSquareCompletionMemNP

/-! # Tests for symmetric Latin square completion -/

namespace CSLibExtTest.Complexity.NPComplete.SymmetricLatinSquareCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion

private def accepts (n : ℕ) (G C : List (List ℕ)) := verify (bitEncode (n, G), bitEncode C)

example : entry [[1, 2], [2]] 1 1 = 0 := rfl

example : symmetricLatinSquareCompletionDec (bitEncode ((0, []) : ℕ × List (List ℕ))) = false := by
  classical
  simp [symmetricLatinSquareCompletionDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion.WellFormed]

example : accepts 2 [[0, 2], [2, 0]] [[1, 2], [2, 1]] = true := by decide +kernel

-- The completion agrees with every clue, but the partial grid is asymmetric.
example : accepts 2 [[0, 2], [0, 0]] [[1, 2], [2, 1]] = false := by decide +kernel

-- A Latin square that is not symmetric.
example : accepts 3 [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
    [[1, 2, 3], [3, 1, 2], [2, 3, 1]] = false := by decide +kernel

-- A symmetric completion with a repeated symbol, and one that changes a clue.
example : accepts 2 [[0, 0], [0, 0]] [[1, 2], [2, 2]] = false := by decide +kernel
example : accepts 2 [[1, 0], [0, 0]] [[2, 1], [1, 2]] = false := by decide +kernel

example : accepts 0 [] [] = false := by decide +kernel
example : accepts 1 [[]] [[1]] = false := by decide +kernel
example : accepts 1 [[0]] [] = false := by decide +kernel
example : verify ([true], bitEncode [[1]]) = false := by decide +kernel
example : verify (bitEncode (1, [[0]]), [true]) = false := by decide +kernel

example : symmetricLatinSquareCompletionDec ∈ Cslib.Complexity.NP :=
  symmetricLatinSquareCompletion_mem_NP

end CSLibExtTest.Complexity.NPComplete.SymmetricLatinSquareCompletionMemNP
