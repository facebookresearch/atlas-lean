/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TravelingTournamentThreeMemNP

/-!
# Tests for the traveling tournament verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.TravelingTournamentThreeMemNP

open MetaMathlibExt.Complexity.NPComplete.TravelingTournamentThree

-- A gap in the index list cannot hide an unchecked round.
example : ¬ Covers [0, 2] 2 := by
  intro h
  have := h.mem (r := 1) (by decide)
  simp at this

-- Four away games are forbidden even when all the opponents differ.
example : ¬ Streaks [0, 1, 2, 3, 4] 1 4 [[1, 2, 3, 4]] [[false, false, false, false]] := by
  intro h
  have k := h 0 (by simp) (by decide) 0 (by simp) (by decide) 1 (by simp) rfl (by decide)
  exact k.2 2 (by simp) rfl (by decide) 3 (by simp) rfl (by decide) ⟨rfl, rfl, rfl⟩

-- Test just the travel check on a single away match: the return trip must also be counted.
example : ¬ Travel ([[0, 5], [5, 0]], 5) [0, 1] 1 0 [[1]] [[false]] [0, 5] [[5]] := by
  intro h
  have e := (h.2.2 0 (by simp) (by decide)).2.2 1 (by simp) rfl
  exact (by decide : 5 + 5 ≠ (5 : ℕ)) e

example : Travel ([[0, 5], [5, 0]], 10) [0, 1] 1 0 [[1]] [[false]] [0, 10] [[5]] := by
  refine ⟨rfl, le_rfl, fun t _ ht => ?_⟩
  obtain rfl : t = 0 := by omega
  exact ⟨rfl, fun _ _ hr => (Nat.not_lt_zero _ hr).elim, by rintro u _ rfl; rfl⟩

-- Extract a verifier that rejects the empty input for every certificate within its bound.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
      (∀ x, travelingTournamentThreeDec x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ v (x, w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval 0 → v ([], w) = false := by
  obtain ⟨p, v, hv, e⟩ := travelingTournamentThree_mem_NP
  refine ⟨p, v, hv, e, fun w hw => Bool.eq_false_iff.mpr fun h => ?_⟩
  have := (e []).2 ⟨w, hw, h⟩
  exact Bool.false_ne_true this

end CSLibExtTest.Complexity.NPComplete.TravelingTournamentThreeMemNP
