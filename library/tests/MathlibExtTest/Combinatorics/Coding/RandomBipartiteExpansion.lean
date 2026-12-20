/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.RandomBipartiteExpansion

/-! # Simultaneous small-set expansion with more left than right vertices -/

namespace MathlibExtTest.Combinatorics.Coding.RandomBipartiteExpansion

open MathlibExt.Combinatorics.Coding.RandomBipartiteExpansion Finset

-- The exact union bound is 6081310015/9020302668, strictly below one. The cutoff is three:
-- degree five alone does not guarantee that triples see nine vertices, or even that pairs see six.
example : ∃ N : Fin 45 → Finset (Fin 40), (∀ i, (N i).card = 5) ∧
    ∀ S : Finset (Fin 45), S.card ≤ 3 → 3 * S.card ≤ (S.biUnion N).card := by
  let b (j : ℕ) := 3 * j - 1
  have hb : ∀ j ∈ Icc 1 3, b j ≤ 40 := by
    intro j hj
    obtain ⟨_, hj'⟩ := mem_Icc.mp hj
    dsimp [b]
    omega
  have h : (∑ j ∈ Icc 1 3, (Nat.choose 45 j : ℚ) * Nat.choose 40 (b j) *
      (((b j).choose 5 : ℚ) / Nat.choose 40 5) ^ j) < 1 := by
    decide +kernel
  obtain ⟨N, hN, hS⟩ := exists_of_sum_choose_lt_one (by decide : 5 ≤ 40) b hb h
  refine ⟨N, hN, fun S hSk ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hlt := hS S hs hSk
    dsimp [b] at hlt
    omega

-- A separate instance of the coarse geometric test, with a four-set cutoff.
example : ∃ N : Fin 51 → Finset (Fin 50), (∀ i, (N i).card = 6) ∧
    ∀ S : Finset (Fin 51), S.card ≤ 4 → 2 * S.card ≤ (S.biUnion N).card := by
  apply exists_of_geometric_bound (by decide) (by decide) (by decide) (by decide)
  decide +kernel

end MathlibExtTest.Combinatorics.Coding.RandomBipartiteExpansion
