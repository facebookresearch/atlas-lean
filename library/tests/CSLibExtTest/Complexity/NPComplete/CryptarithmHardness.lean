/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CryptarithmHardness

/-! # Tests for the graph-to-cryptarithm construction -/

namespace CSLibExtTest.Complexity.NPComplete.CryptarithmHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Cryptarithm

-- A triangle uses all three color bands, exercising both carry columns.
example : cryptarithmDec (bitEncode (instanceOf 3 [(0, 1), (1, 2), (2, 0)])) = true := by
  simp only [cryptarithmDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hb : ∀ e ∈ ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ)), e.1 < 3 ∧ e.2 < 3 := by decide
  refine ⟨wellFormed_instance hb, complete hb (c := fun n => ⟨n % 3, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

-- Two copies of the same vertex cannot occupy distinct digits in the shared edge palette.
example : cryptarithmDec (bitEncode (instanceOf 1 [(0, 0)])) = false := by
  simp only [cryptarithmDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, hf⟩
  have hb : ∀ e ∈ ([(0, 0)] : List (ℕ × ℕ)), e.1 < 1 ∧ e.2 < 1 := by decide
  obtain ⟨c, hc⟩ := sound hb hf
  exact hc (0, 0) (by simp) (rfl : c 0 = c 0)

end CSLibExtTest.Complexity.NPComplete.CryptarithmHardness
