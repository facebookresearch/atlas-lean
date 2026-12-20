/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersMemNP

/-!
# Tests for the Copeland voter-addition verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVoters

example (α : ℚ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    copelandConstructiveControlByAddingVotersDec α ∈ Cslib.Complexity.NP :=
  copelandConstructiveControlByAddingVoters_mem_NP α h₀ h₁

-- Equal ballots are separate voters. A short mask leaves the remaining ballots unselected.
example : masked [true, false, true] [[1, 0], [0, 1], [1, 0], [0, 1]] = [[1, 0], [1, 0]] := by
  decide

-- The two different encodings of 2 in one ballot must count as a repeated name.
private def repeated : List Bool := delimit [] ++ delimit [false] ++ delimit [false, true]

example : validVote (encodeNat 3) repeated ≠ true := by
  have h : bitDecode repeated = some ([0, 2, 2] : List ℕ) := by decide +kernel
  rw [Ne, validVote_iff h, decode_encodeNat]
  decide

-- With no voters all candidates tie, so only a singleton can have a unique winner.
example (α : ℚ) (hα : 0 ≤ α) (n : ℕ) (hn : 0 < n) :
    verify α (bitEncode ((n, [], [], 0, 0) : Instance), []) = true ↔ n = 1 := by
  rw [verify_iff hα (bitDecode_bitEncode _)]
  change (WellFormed ((n, [], [], 0, 0) : Instance) ∧ 0 ≤ 0 ∧ IsUniqueCopelandWinner α n [] 0) ↔ _
  simp [WellFormed, hn, empty_winner α hn]

-- One win and one tie give 3 scaled points; two ties give 2.
example : score (1 / 2) [[1, 0, 2], [0, 2, 1]] [1, 0, 2] 0 = 3 ∧
    score (1 / 2) [[1, 0, 2], [0, 2, 1]] [1, 0, 2] 1 = 2 := by
  decide +kernel

-- The witness cannot rescue malformed input or select more voters than the budget.
example (α : ℚ) (w : List Bool) : verify α ([], w) = false := by
  have h : bitDecode (α := Instance) [] = none := rfl
  simp [verify, h]

example : verify 1 (bitEncode ((2, [], [[0, 1]], 0, 0) : Instance), [true]) ≠ true := by
  rw [Ne, verify_iff (by decide : (0 : ℚ) ≤ 1) (bitDecode_bitEncode _)]
  exact fun h => Nat.not_succ_le_zero 0 h.2.1

end CSLibExtTest.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersMemNP
