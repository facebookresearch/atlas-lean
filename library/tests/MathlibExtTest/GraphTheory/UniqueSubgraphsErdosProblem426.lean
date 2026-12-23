/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.UniqueSubgraphsErdosProblem426

/-! # Tests for `MathlibExt.GraphTheory.UniqueSubgraphsErdosProblem426` -/

namespace MathlibExtTest.GraphTheory.UniqueSubgraphsErdosProblem426

open Filter SimpleGraph MathlibExt.GraphTheory.ErdosProblem426Wanted

-- The companion proposition follows directly from the theorem.
example : disprovedForm := conjecture_refuted

-- For every `c > 0`, all graphs on sufficiently many vertices have fewer than
-- `c * 2 ^ (n choose 2) / n!` unique subgraphs.
example (c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n),
    (uniqueSubgraphCount H : ℝ) < c * (2 ^ n.choose 2 / n.factorial) := by
  by_contra h
  exact conjecture_refuted ⟨c, hc, by simpa only [not_eventually, not_forall, not_lt] using h⟩

-- A graph with no edges has exactly one unique subgraph, namely itself.
private theorem uniqueSubgraphCount_bot (n : ℕ) :
    uniqueSubgraphCount (⊥ : SimpleGraph (Fin n)) = 1 := by
  rw [uniqueSubgraphCount, Set.ncard_eq_one]
  refine ⟨⊥, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨le_rfl, ⊥, ⟨le_rfl, ⟨Iso.refl⟩⟩,
    fun G hG => le_bot_iff.mp hG.1⟩, fun G hG => le_bot_iff.mp hG.1⟩⟩

-- For a single `n` the bound does hold for some positive constant, so the theorem needs the same
-- constant for infinitely many `n`.
example (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ H : SimpleGraph (Fin n),
    c * (2 ^ n.choose 2 / n.factorial) ≤ (uniqueSubgraphCount H : ℝ) := by
  have h : (0 : ℝ) < 2 ^ n.choose 2 / n.factorial :=
    div_pos (pow_pos two_pos _) (Nat.cast_pos.mpr n.factorial_pos)
  refine ⟨(2 ^ n.choose 2 / n.factorial)⁻¹, inv_pos.mpr h, ⊥, ?_⟩
  rw [uniqueSubgraphCount_bot, inv_mul_cancel₀ h.ne', Nat.cast_one]

end MathlibExtTest.GraphTheory.UniqueSubgraphsErdosProblem426
