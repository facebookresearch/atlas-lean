/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.Parameterized.PermutationConsensus

namespace Cslib.Complexity.PermutationConsensus

open MetaMathlibExt.BitstringEncoding (bitEncode)

private abbrev id₄ : List ℕ := [1, 2, 3, 4]
private abbrev id₃ : List ℕ := [1, 2, 3]

-- One letter in each exchanged block, but two letters in the gap.
example : within (.moves .swap) id₄ [4, 2, 3, 1] 1 = true ∧
    within (.moves .blockInterchange) id₄ [4, 2, 3, 1] 1 = true ∧
    within (.moves .transposition) id₄ [4, 2, 3, 1] 1 = false := by decide

-- A gapped exchange involving a two-letter block is neither a swap nor a transposition.
example : within (.moves .blockInterchange) id₄ [4, 3, 1, 2] 1 = true ∧
    within (.moves .swap) id₄ [4, 3, 1, 2] 1 = false ∧
    within (.moves .transposition) id₄ [4, 3, 1, 2] 1 = false := by decide

-- An unrestricted adjacent-block exchange need not be short. Two short moves suffice.
example : within (.moves .transposition) id₄ [3, 4, 1, 2] 1 = true ∧
    within (.moves .shortBlock) id₄ [3, 4, 1, 2] 1 = false ∧
    within (.moves .shortBlock) id₄ [3, 4, 1, 2] 2 = true := by decide

-- A skip and a hop are allowed; a hop is not a swap.
example : within (.moves .shortBlock) id₃ [2, 1, 3] 1 = true ∧
    within (.moves .shortBlock) id₃ [3, 1, 2] 1 = true ∧
    within (.moves .swap) id₃ [3, 1, 2] 1 = false := by decide

-- Reversing the interior loses both sentinel edges and both ordered interior edges.
example : breakpoints id₃ [3, 2, 1] = 4 ∧ breakpoints [] [] = 0 := by decide

private abbrev rows : List (List ℕ) := [id₃, id₃, [2, 3, 1]]

-- The order of the enumeration does not affect an existential search. Evaluate the
-- structurally recursive enumeration in the tests, keeping the production search in the goal.
private theorem checkAnyCenter (xs : List ℕ) (p : List ℕ → Bool) {answer : Bool}
    (h : xs.permutations'.any p = answer) : xs.permutations.any p = answer := by
  have same : xs.permutations.any p = xs.permutations'.any p := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_permutations, List.mem_permutations']
  exact same.trans h

-- At the same threshold the two decisions differ, even on the same three rows.
example : language (.moves .swap) .median (some 3) (bitEncode ((rows, 1) : Instance)) = false ∧
    language (.moves .swap) .closest (some 3) (bitEncode ((rows, 1) : Instance)) = true := by
  simp only [language_encode]
  constructor
  · change id₃.permutations.any (fun s => fits (.moves .swap) .median s rows 1) = false
    apply checkAnyCenter
    decide
  · change id₃.permutations.any (fun s => fits (.moves .swap) .closest s rows 1) = true
    apply checkAnyCenter
    decide

-- The repeated input attains the optimum sum 2 but not radius 1. The permutation
-- [2,1,3], not an input, attains radius 1 but fails at the optimum sum.
example : fits (.moves .swap) .median id₃ rows 2 = true ∧
    fits (.moves .swap) .closest id₃ rows 1 = false ∧
    fits (.moves .swap) .closest [2, 1, 3] rows 1 = true ∧
    fits (.moves .swap) .median [2, 1, 3] rows 2 = false ∧
    accepts (.moves .swap) .closest none (rows, 0) = false := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  change id₃.permutations.any (fun s => fits (.moves .swap) .closest s rows 0) = false
  apply checkAnyCenter
  decide

-- [2,1,3] is not an optimal swap-MEDIAN center: the rows admit a center at sum 2, but
-- [2,1,3] does not fit at that threshold.
example : ¬ IsOptimal (.moves .swap) .median [2, 1, 3] rows := by
  rintro ⟨-, -, h⟩
  have hacc : accepts (.moves .swap) .median none (rows, 2) = true := by
    change id₃.permutations.any (fun s => fits (.moves .swap) .median s rows 2) = true
    apply checkAnyCenter
    decide
  have hfit : fits (.moves .swap) .median [2, 1, 3] rows 2 = false := by decide
  simp [h 2 hacc] at hfit

-- Two nonidentity components of different degrees; the separator is an interior letter.
example : frame (separatedUnion [2, 1] [2, 3, 1]) = [0, 2, 1, 3, 5, 6, 4, 7] := rfl

-- Three distinct source rows. Check all eighteen component placements, including
-- the gaps: substituting a cyclic shift for either of the last two rows changes the test.
private abbrev targets : List (List ℕ) :=
  [[1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 18, 17, 19, 20, 21, 23, 22],
   [2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 14, 16, 17, 19, 18, 20, 22, 21, 23],
   [1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11, 12, 14, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23]]

example : closestTriple id₃ [2, 1, 3] [1, 3, 2] = targets := rfl

example : tripleMap (bitEncode (([id₃, [2, 1, 3], [1, 3, 2]], 2) : Instance)) =
    bitEncode ((targets, 4) : Instance) := by
  simp only [tripleMap, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  rfl

-- Degree zero, malformed interiors, mixed degrees, and the fixed-cardinality boundary.
example : wellFormed [[]] = true ∧ wellFormed [] = false ∧
    wellFormed [[0, 1], [1, 2]] = false ∧ wellFormed [[1, 1]] = false ∧
    wellFormed [[1, 2], [1]] = false ∧
    accepts .breakpoint .closest (some 3) ([[1]], 0) = false ∧
    accepts .breakpoint .closest none ([[1]], 0) = true := by decide

example : language (.moves .blockInterchange) .closest (some 3) [true] = false := rfl

-- Even a truncated input is sent to a valid three-row no-instance, not a smaller slice.
example : tripleMap [true] = bitEncode (([[1, 2], [2, 1], [1, 2]], 0) : Instance) ∧
    accepts (.moves .blockInterchange) .closest (some 3) ([[1, 2], [2, 1], [1, 2]], 0) = false := by
  refine ⟨rfl, ?_⟩
  change ([1, 2] : List ℕ).permutations.any (fun s =>
    fits (.moves .blockInterchange) .closest s [[1, 2], [2, 1], [1, 2]] 0) = false
  apply checkAnyCenter
  decide

end Cslib.Complexity.PermutationConsensus
