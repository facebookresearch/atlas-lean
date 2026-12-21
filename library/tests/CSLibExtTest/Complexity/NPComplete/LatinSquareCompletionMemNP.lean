/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LatinSquareCompletionMemNP

/-!
# Tests for the Latin square completion verifier

Exercise the checks on encoded instances and certificates, including indices supplied out of
order, a missing index, invalid lines, an overwritten clue and malformed bit strings.
-/

namespace CSLibExtTest.Complexity.NPComplete.LatinSquareCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion

private def puzzle := bitEncode ((2, [[1, 0], [0, 0]]) : LatinSquareCompletionInstance)

private def witness (C : List (List ℕ)) (J : List ℕ := [0, 1, 2]) := bitEncode (J, C)

example : verify (puzzle, witness [[1, 2], [2, 1]]) = true := by decide +kernel

example : verify (puzzle, witness [[1, 2], [2, 1]] [2, 0, 1, 0]) = true := by decide +kernel

example : verify (puzzle, witness [[1, 2], [2, 1]] [0, 2]) = false := by decide +kernel

-- Correct rows, repeated columns' entries.
example : verify (puzzle, witness [[1, 2], [1, 2]]) = false := by decide +kernel

-- Correct columns, repeated rows' entries.
example : verify (puzzle, witness [[1, 1], [2, 2]]) = false := by decide +kernel

-- A Latin square with the wrong top-left entry.
example : verify (puzzle, witness [[2, 1], [1, 2]]) = false := by decide +kernel

example : verify (puzzle, witness [[1, 2], [2]]) = false := by decide +kernel

example : verify (puzzle, [true]) = false := by decide +kernel

example : verify ([true], witness [[1, 2], [2, 1]]) = false := by decide +kernel

example : latinSquareCompletionDec (bitEncode ((0, []) : LatinSquareCompletionInstance)) = false := by
  classical
  simp [latinSquareCompletionDec, WellFormed]

example : latinSquareCompletionDec ∈ Cslib.Complexity.NP := latinSquareCompletion_mem_NP

end CSLibExtTest.Complexity.NPComplete.LatinSquareCompletionMemNP
