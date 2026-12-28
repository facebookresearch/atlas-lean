/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomWalkFavouriteSites

open MathlibExt.Probability.RandomWalkFavouriteSitesErdosProblem1166Wanted

-- After one step the origin and its neighbour tie. After the return, the neighbour
-- is no longer a favourite, but still belongs to the union in the theorem.
private def steps (i : ℕ) : ℤ × ℤ := if i = 0 then (1, 0) else (-1, 0)

example : localTime steps 0 (0, 0) = 1 ∧ localTime steps 2 (0, 0) = 2 := by decide

private lemma tie : (1, 0) ∈ favouriteSites steps 1 := by
  intro y
  by_cases h : y = 0
  · rw [h]; decide
  · by_cases h' : y = (1, 0)
    · rw [h']
    · have h0 : localTime steps 1 y = 0 := by
        simp only [localTime, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range]
        intro i hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact fun he ↦ h (he.symm.trans (by decide))
        · exact fun he ↦ h' (he.symm.trans (by decide))
      rw [h0]
      exact Nat.zero_le _

example : (1, 0) ∉ favouriteSites steps 2 ∧
    (1, 0) ∈ ⋃ k ∈ Finset.range (2 + 1), favouriteSites steps k := by
  refine ⟨fun h ↦ ?_, Set.mem_iUnion₂.mpr ⟨1, by decide, tie⟩⟩
  exact (by decide : ¬localTime steps 2 (0, 0) ≤ localTime steps 2 (1, 0)) (h (0, 0))
