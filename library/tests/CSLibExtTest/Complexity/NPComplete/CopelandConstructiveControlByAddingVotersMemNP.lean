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

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVoters

example (α : ℚ) (h₀ : 0 ≤ α) :
    copelandConstructiveControlByAddingVotersDec α ∈ Cslib.Complexity.NP :=
  copelandConstructiveControlByAddingVoters_mem_NP α h₀

-- Equal ballots are separate voters. A short mask leaves the remaining ballots unselected.
example : masked [true, false, true] [[1, 0], [0, 1], [1, 0], [0, 1]] = [[1, 0], [1, 0]] := by
  decide

-- The two different encodings of 2 in one ballot must count as a repeated name.
private def repeated : List Bool := delimit [] ++ delimit [false] ++ delimit [false, true]

example : (bitDecode repeated).map (validVote 3) = some false := by
  have h : bitDecode repeated = some ([0, 2, 2] : List ℕ) := by decide +kernel
  rw [h]
  decide

-- With no voters all candidates tie, so only a singleton can have a unique winner.
example (α : ℚ) (hα : 0 ≤ α) (n : ℕ) (hn : 0 < n) :
    check α (n, [], [], 0, 0) [] = true ↔ n = 1 := by
  rw [check_iff hα]
  change (WellFormed ((n, [], [], 0, 0) : Instance) ∧ 0 ≤ 0 ∧ IsUniqueCopelandWinner α n [] 0) ↔ _
  simp [WellFormed, hn, empty_winner α hn]

-- One win and one tie give 3 scaled points; two ties give 2.
example : score (1 / 2) [[1, 0, 2], [0, 2, 1]] [1, 0, 2] 0 = 3 ∧
    score (1 / 2) [[1, 0, 2], [0, 2, 1]] [1, 0, 2] 1 = 2 := by
  decide +kernel

-- Undecodable input is rejected by the decision problem.
example (α : ℚ) : copelandConstructiveControlByAddingVotersDec α [] = false := rfl

-- The same winning ballot can be added only when the budget allows it.
example : check 1 (2, [], [[0, 1]], 0, 0) [true] = false := by decide +kernel

example : check 1 (2, [], [[0, 1]], 0, 1) [true] = true := by decide +kernel

-- Even a ballot left out by the mask must be a ranking.
example : check 1 (2, [[0, 1]], [[1, 1]], 0, 0) [false] = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersMemNP
