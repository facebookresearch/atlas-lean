/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersHardness

/-!
# Tests for the reduction to Copeland voter addition
-/

namespace CSLibExtTest.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersHardness

open MetaMathlibExt.Complexity.NPComplete.CopelandConstructiveControlByAddingVoters
open MetaMathlibExt.BitstringEncoding

example (α : ℚ) (h₀ : 0 ≤ α) (h₁ : α ≤ 1) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
      (copelandConstructiveControlByAddingVotersDec α) :=
  satDec_polyManyOneRed_copelandConstructiveControlByAddingVoters α h₀ h₁

-- Reject a missing header and an oversized quota before enumerating the candidates.
example : reduce [] = bitEncode reject ∧ convert (2 ^ 100, [[0, 1, 2]]) = reject := by
  decide

-- Check length, distinctness and range even for unselected ballots.
example : ballot 3 [0, 1] = [] ∧ ¬ WellFormed (convert (1, [[0, 0, 1]])) ∧
    ¬ WellFormed (convert (1, [[0, 1, 3]])) := by
  refine ⟨rfl, ?_⟩
  change ¬ WellFormed (election 1 [[0, 0, 1]]) ∧ ¬ WellFormed (election 1 [[0, 1, 3]])
  simp [election_wf, MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets.WellFormed]

-- Empty cover: the three fixed votes already give the distinguished candidate a majority.
example : IsUniqueCopelandWinner 0 2 (registered 0 0) 0 := by
  simpa using (winner_iff (α := 0) le_rfl zero_le_one 0 (q := 0) (S := [])
    le_rfl (by simp)).mpr ⟨rfl, by simp⟩

-- Even with full tie credit the preferred candidate needs the sole available vote.
example : ¬ IsUniqueCopelandWinner 1 5 (registered 3 1) 3 ∧
    IsUniqueCopelandWinner 1 5 (registered 3 1 ++ [[3, 4, 0, 1, 2]]) 3 := by
  constructor
  · intro h
    have he := (winner_iff (α := 1) zero_le_one le_rfl 3 (q := 1) (S := [])
      (by decide) (by simp)).mp h
    exact Nat.zero_ne_one he.1
  · apply (winner_iff (α := 1) zero_le_one le_rfl 3 (q := 1) (S := [[0, 1, 2]])
      le_rfl (by simp)).mpr
    exact ⟨rfl, by decide⟩

-- Equal votes remain distinct, but taking the same triple twice misses three candidates.
example : ¬ IsUniqueCopelandWinner 1 8
    (registered 6 2 ++ [[3, 4, 5, 6, 7, 0, 1, 2], [3, 4, 5, 6, 7, 0, 1, 2]]) 6 := by
  intro win
  have h := (winner_iff (α := 1) zero_le_one le_rfl 6 (q := 2) (S := [[0, 1, 2], [0, 1, 2]])
    le_rfl (by simp)).mp win
  exact (by decide : 3 ∉ ([[0, 1, 2], [0, 1, 2]] : List (List ℕ)).flatten) (h.2 3 (by decide))

end CSLibExtTest.Complexity.NPComplete.CopelandConstructiveControlByAddingVotersHardness
