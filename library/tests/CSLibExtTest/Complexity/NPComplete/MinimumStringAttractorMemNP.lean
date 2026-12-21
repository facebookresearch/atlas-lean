/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP

/-!
# Tests for MINIMUM STRING ATTRACTOR

A repeated letter need only be marked at one occurrence in the two-letter example. A zero budget
separates the empty word from a singleton, and a truncated frame fails to decode.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumStringAttractorMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

-- The unmarked second letter has another occurrence at the marked first position.
example : minimumStringAttractorDec
    (bitEncode (([37, 37], 1) : MinimumStringAttractorInstance)) = true := by
  classical
  simp only [minimumStringAttractorDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨{0}, ⟨by simp, ?_⟩, by decide⟩
  intro i j hij hj
  change j < 2 at hj
  have h : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, 0, by decide, by decide, rfl, 0, by simp, le_rfl, le_rfl⟩
  · exact ⟨0, 1, by decide, by decide, rfl, 0, by simp, le_rfl, by decide⟩
  · exact ⟨0, 0, by decide, by decide, rfl, 0, by simp, le_rfl, le_rfl⟩

example : minimumStringAttractorDec
    (bitEncode (([], 0) : MinimumStringAttractorInstance)) = true := by
  classical
  simp only [minimumStringAttractorDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨∅, by simp [IsStringAttractor], le_rfl⟩

example : minimumStringAttractorDec
    (bitEncode (([0], 0) : MinimumStringAttractorInstance)) = false := by
  classical
  simp only [minimumStringAttractorDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨Γ, hΓ, hp⟩
  obtain ⟨_, _, -, -, -, x, hx, -⟩ := hΓ.2 0 0 le_rfl (by decide)
  exact (Nat.not_lt_of_ge hp) (Finset.card_pos.mpr ⟨x, hx⟩)

example : minimumStringAttractorDec [true] = false := by
  have hd : bitDecode (α := MinimumStringAttractorInstance) [true] = none := rfl
  simp [minimumStringAttractorDec, hd]

example : minimumStringAttractorDec ∈ Cslib.Complexity.NP := minimumStringAttractor_mem_NP

end CSLibExtTest.Complexity.NPComplete.MinimumStringAttractorMemNP
