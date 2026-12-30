/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UnitDistanceConjectureFalse

/-!
# Tests for planar unit distances
-/

open MathlibExt.Combinatorics.UnitDistanceConjectureFalseWanted.Combinatorics

example (x : EuclideanSpace ℝ (Fin 2)) : unitDist {x} = 0 := by
  have h := unitDistNum_le_choose_two ({x} : Finset _)
  rw [Finset.card_singleton, Nat.choose_eq_zero_of_lt (by decide : 1 < 2)] at h
  exact Nat.eq_zero_of_le_zero h

example : ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    N < P.card ∧ (P.card : ℝ) ^ (1 + δ) ≤ (unitDistNum P : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := erdos_unit_distance_conjecture_false
  refine ⟨δ, hδ, fun N => ?_⟩
  obtain ⟨n, P, hn, rfl, hP⟩ := h (N + 1)
  exact ⟨P, hn, hP⟩
