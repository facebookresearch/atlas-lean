/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumTSpannerHardness

/-!
# Tests of the vertex-cover to spanner reduction

Check the precise output for an empty graph, budgets and sizes at and above the
stretch boundary, and rejection of malformed matrices and impossible exact sizes.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumTSpannerHardness

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner Reduction

example : convertCover 0 (encodeKG 0 0 []) =
    bitEncode ((3, [(0, 1), (0, 2), (1, 2)], 2) : MinimumTSpannerInstance) := by decide

example : convertCover 1 (encodeKG 2 1 []) = [] := by decide
example : convertCover 0 (encodeKG 0 2 []) = [] := by decide
example : convertCover 2 (encodeKG 1 2 [true, false]) = [] := by decide
example : convertCover 0 [true] = [] := by decide

example : target 0 2 1 [(0, 1)] |>.2.2 = 11 := by decide

example : let i := target 2 2 1 [(0, 1)]
    i.1 = 28 ∧ i.2.1.length = 38 ∧ i.2.2 = 29 := by decide

example (s : ℕ) : minimumTSpannerDec (s + 2) (bitEncode (target s 2 0 [(0, 1)])) = false := by
  classical
  rw [Bool.eq_false_iff]
  simp only [minimumTSpannerDec, bitDecode_bitEncode, target_iff s 2 0 [(0, 1)] (by simp)]
  simp [Covered]

example (s : ℕ) : minimumTSpannerDec (s + 2) (bitEncode (target s 3 1 [(0, 1), (1, 2)])) = true := by
  classical
  simp only [minimumTSpannerDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply (target_iff s 3 1 [(0, 1), (1, 2)] (by simp)).mpr
  exact ⟨{1}, by simp, by simp, by simp⟩

example (t : ℕ) (ht : 2 ≤ t) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (minimumTSpannerDec t) :=
  satDec_polyManyOneRed_minimumTSpanner t ht

end CSLibExtTest.Complexity.NPComplete.MinimumTSpannerHardness
