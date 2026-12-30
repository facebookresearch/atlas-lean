/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.BlockCodingOfInfiniteWords

/-!
# Tests for `CSLibExt.TheoryOfComputation.BlockCodingOfInfiniteWords`

The coding of any infinite word `x` begins with `A 0 x(1) B 0 0 x(2) A`: its letters at the
positions `0` to `7` are `A`, `0`, `x 0`, `B`, `0`, `0`, `x 1` and `A`.
-/

namespace CSLibExtTest.TheoryOfComputation.BlockCodingOfInfiniteWords

open Cslib Cslib.BlockCodingOfInfiniteWords

/-- Every block is nonempty. -/
private theorem block_length_pos {α : Type*} (x : ℕ → α) (n : ℕ) : 0 < (block x n).length := by
  simp [block]

/-- The letter at position `cumLen n + k` of the coding is the letter `k` of block `n`. -/
private theorem blockCoding_cumLen_add {α : Type*} (x : ℕ → α) {n k : ℕ}
    (hk : k < (block x n).length) :
    blockCoding x ((⟨block x⟩ : ωSequence (List (BlockLetter α))).cumLen n + k) =
      (block x n)[k] :=
  ωSequence.flatten_get_add _ hk (block_length_pos x)

example {α : Type*} (x : ℕ → α) :
    blockCoding x 0 = .sepA ∧ blockCoding x 1 = .zero ∧ blockCoding x 2 = .letter (x 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [block] using blockCoding_cumLen_add x (n := 0) (k := 0) (by simp [block])
  · simpa [block] using blockCoding_cumLen_add x (n := 0) (k := 1) (by simp [block])
  · simpa [block] using blockCoding_cumLen_add x (n := 0) (k := 2) (by simp [block])

example {α : Type*} (x : ℕ → α) :
    blockCoding x 3 = .sepB ∧ blockCoding x 4 = .zero ∧ blockCoding x 5 = .zero ∧
      blockCoding x 6 = .letter (x 1) ∧ blockCoding x 7 = .sepA := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [block, ωSequence.cumLen] using
      blockCoding_cumLen_add x (n := 1) (k := 0) (by simp [block])
  · simpa [block, ωSequence.cumLen] using
      blockCoding_cumLen_add x (n := 1) (k := 1) (by simp [block])
  · simpa [block, ωSequence.cumLen] using
      blockCoding_cumLen_add x (n := 1) (k := 2) (by simp [block])
  · simpa [block, ωSequence.cumLen] using
      blockCoding_cumLen_add x (n := 1) (k := 3) (by simp [block])
  · simpa [block, ωSequence.cumLen] using
      blockCoding_cumLen_add x (n := 2) (k := 0) (by simp [block])

end CSLibExtTest.TheoryOfComputation.BlockCodingOfInfiniteWords
