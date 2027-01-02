/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OrdinaryLinesGrowthErdosProblem210OrdinaryLinesTendToInfinityHolds

/-!
# Consequences of the growth of the number of ordinary lines
-/

namespace MathlibExtTest.Geometry.OrdinaryLinesGrowthErdosProblem210OrdinaryLinesTendToInfinityHolds

open MathlibExt.Geometry.OrdinaryLinesGrowthErdosProblem210Wanted

example (K : ℕ) :
    ∃ N : ℕ, ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) →
      (ordinaryLines s).ncard ≤ K → s.card < N := by
  obtain ⟨N, hN⟩ := ordinaryLinesTendToInfinity_holds (K + 1)
  refine ⟨N, fun s hs hK ↦ lt_of_not_ge fun hn ↦ ?_⟩
  exact (Nat.not_succ_le_self K) ((hN s hn hs).trans hK)

example :
    ∃ N : ℕ, ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      N ≤ s.card → ¬ Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ L₁ ∈ ordinaryLines s, ∃ L₂ ∈ ordinaryLines s, L₁ ≠ L₂ := by
  obtain ⟨N, hN⟩ := ordinaryLinesTendToInfinity_holds 2
  refine ⟨N, fun s hcard hs ↦ ?_⟩
  have htwo : 1 < (ordinaryLines s).ncard := hN s hcard hs
  have hfinite := Set.finite_of_ncard_pos (Nat.zero_lt_of_lt htwo)
  obtain ⟨L₁, L₂, h₁, h₂, hne⟩ := (Set.one_lt_ncard_iff hfinite).mp htwo
  exact ⟨L₁, h₁, L₂, h₂, hne⟩

end MathlibExtTest.Geometry.OrdinaryLinesGrowthErdosProblem210OrdinaryLinesTendToInfinityHolds
