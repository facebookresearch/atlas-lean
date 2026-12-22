/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.STCONNLComplete

namespace MetaMathlibExt.Complexity.KeyTheorems.STCONNLComplete

open MetaMathlibExt.BitstringEncoding

private abbrev Instance := ℕ × List (ℕ × ℕ) × ℕ × ℕ

example : stconDec [] = false := rfl

-- This incomplete nested frame occurs in the edge list, not at the first header.
example : stconDec (delimit [true] ++ delimit [true] ++ [false]) = false := rfl

-- A noncanonical natural-number payload may still decode. Do not reject it by re-encoding.
example : bitDecode (α := Instance) [true, false, false, false, false] = some (2, [], 0, 0) := rfl

example : [true, false, false, false, false] ≠ bitEncode ((2, [], 0, 0) : Instance) := by decide

example : stconDec [true, false, false, false, false] = true := by
  have h : bitDecode (α := Instance) [true, false, false, false, false] = some (2, [], 0, 0) := rfl
  simp only [stconDec, h, decide_eq_true_eq]
  exact ⟨by decide, by decide, [0], by simp, rfl, rfl, by simp, by simp⟩

example (k : ℕ) : (bitEncode ((2 ^ k, [], 0, 0) : Instance)).length = 2 * k + 5 := by
  change (delimit (bitEncode (2 ^ k : ℕ)) ++ [false, false]).length = _
  simp [Nat.size_pow]; omega

example : stconDec (bitEncode ((3, [(0, 1), (1, 0), (1, 2)], 0, 2) : Instance)) = true := by
  simp only [stconDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by decide, by decide, [0, 1, 2], by decide, rfl, rfl, by decide, ?_⟩
  intro i hi
  have h : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases h with rfl | rfl <;> decide

example : stconDec (bitEncode ((0, [], 0, 0) : Instance)) = false := by
  simp [stconDec]

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

example : stconDec ∈ NL := stcon_nl_complete.1

example (L : DecisionProblem) (h : L ∈ NL) : LogSpaceRed L stconDec := stcon_nl_complete.2 L h

end MetaMathlibExt.Complexity.KeyTheorems.STCONNLComplete
