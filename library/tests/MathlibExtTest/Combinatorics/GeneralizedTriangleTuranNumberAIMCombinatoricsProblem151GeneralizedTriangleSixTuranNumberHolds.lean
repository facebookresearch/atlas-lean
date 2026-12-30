/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151GeneralizedTriangleSixTuranNumberHolds
import Mathlib

/-!
# Tests for the Turán number of the generalized triangle of rank six
-/

namespace MathlibExtTest.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151GeneralizedTriangleSixTuranNumberHolds

open MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

/-- For all large `n`, every blow-up of a suitable Steiner system is a lower bound for the Turán
number, and some blow-up attains it. -/
example : ∃ D : Finset (Finset (Fin 12)), IsSteinerSystem 5 6 12 D ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (∀ φ : Fin n → Fin 12, (blowUp D 6 φ).card ≤ generalizedTriangleTuranNumber 6 n) ∧
      ∃ φ : Fin n → Fin 12, (blowUp D 6 φ).card = generalizedTriangleTuranNumber 6 n := by
  obtain ⟨D, hD, n₀, h⟩ := generalizedTriangleSixTuranNumber_holds
  refine ⟨D, hD, n₀, fun n hn => ?_⟩
  rw [h n hn]
  refine ⟨fun φ => Finset.le_sup (f := fun φ => (blowUp D 6 φ).card) (Finset.mem_univ φ), ?_⟩
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n → Fin 12))
    Finset.univ_nonempty fun φ => (blowUp D 6 φ).card
  exact ⟨φ, hφ.symm⟩

/-- For all large `n`, a `6`-uniform family with more edges than every blow-up of the Steiner
system contains a generalized triangle. -/
example : ∃ D : Finset (Finset (Fin 12)), IsSteinerSystem 5 6 12 D ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ G : Finset (Finset (Fin n)), SetFamily.IsUniform G 6 → maxBlowUpSize D 6 n < G.card →
      ContainsGeneralizedTriangle 6 G := by
  obtain ⟨D, hD, n₀, h⟩ := generalizedTriangleSixTuranNumber_holds
  refine ⟨D, hD, n₀, fun n hn G hG hlt => ?_⟩
  by_contra hT
  rw [← h n hn] at hlt
  refine absurd hlt (not_lt.2 (le_csSup ⟨Fintype.card (Finset (Fin n)), ?_⟩ ⟨G, hG, hT, rfl⟩))
  rintro m ⟨G', -, -, rfl⟩
  exact Finset.card_le_univ G'

end MathlibExtTest.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151GeneralizedTriangleSixTuranNumberHolds
