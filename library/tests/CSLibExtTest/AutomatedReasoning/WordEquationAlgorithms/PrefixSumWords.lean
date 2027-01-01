/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.PrefixSumWords
import Mathlib.Tactic.NormNum

/-! Prefix sums with negative letters, empty blocks and zero-sum repetitions. -/

namespace Cslib.AutomatedReasoning.NumericWord

private abbrev realLetters := Function.Embedding.refl ℝ

example : Nonempty (Bool ↪ ℝ) := exists_real_embedding Bool

example : prefixSumWord realLetters [] = [] := rfl

example : prefixSumWord realLetters [2, -5, 4] = [2, -3, 1] := by
  norm_num [prefixSumWord, wordSum, realLetters]

example : shiftedPrefixSumWord realLetters (-1) [2, -5, 4] = [1, -4, 0] := by
  norm_num [shiftedPrefixSumWord, prefixSumWord, wordSum, realLetters]

example : (shiftedPrefixSumWord realLetters (-1) [2, -5, 4]).min (by
    simp [shiftedPrefixSumWord, prefixSumWord]) = -4 := by
  rw [(extrema_shiftedPrefixSumWord realLetters (w := [2, -5, 4]) (by simp) (-1)).2]
  norm_num [prefixSumWord, wordSum, realLetters, List.min_cons, min_def]

example : prefixSumWord realLetters [[2, -5], [], [4]].flatten =
    prefixSumWord realLetters [2, -5] ++ shiftedPrefixSumWord realLetters (-3) [4] := by
  have hr : List.finRange ([[2, -5], [], [4]] : List (List ℝ)).length = [0, 1, 2] := by decide
  rw [prefixSumWord_flatten, hr]
  norm_num [shiftedPrefixSumWord, prefixSumWord, wordSum, realLetters]

example : prefixSumWord realLetters (List.replicate 3 [2, -2]).flatten =
    (List.replicate 3 [2, 0]).flatten := by
  rw [prefixSumWord_replicate realLetters (by norm_num [IsZeroSum, wordSum, realLetters])]
  norm_num [prefixSumWord, wordSum, realLetters]

end Cslib.AutomatedReasoning.NumericWord
