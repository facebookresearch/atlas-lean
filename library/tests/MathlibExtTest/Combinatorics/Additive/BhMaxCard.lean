/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.BhMaxCard
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.Combinatorics.Additive.BhMaxCard` -/

namespace MathlibExtTest.Combinatorics.Additive.BhMaxCard

open MetaMathlibExt AdditiveCombinatorics

-- There is no `B_0`-set, so both quantities take their default value `0` at `h = 0`.
example (n : ℕ) : bhMaxCard 0 n = 0 := by
  refine Nat.le_zero.mp (csSup_le' ?_)
  rintro k ⟨A, -, hA, -⟩
  exact absurd hA.2.1 (lt_irrefl 0)

example (k : ℕ) : bhMinLength 0 k = 0 := by
  refine Nat.sInf_eq_zero.mpr (.inr (Set.eq_empty_of_forall_notMem ?_))
  rintro n ⟨A, -, hA, -⟩
  exact absurd hA.2.1 (lt_irrefl 0)

/-- `{1, 2, 3}` is not a `B_2`-set, since `1 + 3 = 2 + 2`. -/
private theorem not_isBhSet_Icc : ¬ IsBhSet ((Finset.Icc 1 3 : Finset ℕ) : Set ℕ) 2 := fun h ↦
  absurd (h.2.2 [1, 3] [2, 2] (by simp) (by simp) rfl rfl (by simp) (by simp) rfl) (by decide)

/-- `{1, 2, 4}` is a `B_2`-set. -/
private theorem isBhSet_one_two_four : IsBhSet (({1, 2, 4} : Finset ℕ) : Set ℕ) 2 := by
  refine ⟨⟨1, by simp⟩, two_pos, fun l₁ l₂ m₁ m₂ len₁ len₂ _ _ hsum ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp len₁
  obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp len₂
  have key : ∀ a ∈ ({1, 2, 4} : Finset ℕ), ∀ b ∈ ({1, 2, 4} : Finset ℕ),
      ∀ c ∈ ({1, 2, 4} : Finset ℕ), ∀ d ∈ ({1, 2, 4} : Finset ℕ),
      a + b = c + d → [a, b].Perm [c, d] := by decide
  exact key a (m₁ a (by simp)) b (m₁ b (by simp)) c (m₂ c (by simp)) d (m₂ d (by simp)) hsum

-- The bound from the prime power `q = 2` is attained: `2 ^ 2 ≤ 3 + 1` and `R_2(3) = 2`.
example : bhMaxCard 2 3 = 2 := by
  refine le_antisymm (csSup_le' ?_)
    (le_bhMaxCard_of_isPrimePow le_rfl Nat.prime_two.isPrimePow (by norm_num))
  rintro k ⟨A, hA, hB, rfl⟩
  by_contra! h
  exact not_isBhSet_Icc (Finset.eq_of_subset_of_card_le hA (by rw [Nat.card_Icc]; omega) ▸ hB)

-- `{1, 2, 4}` is the shortest `B_2`-set of three positive integers: `R_2⁻¹(3) = 4`.
example : bhMinLength 2 3 = 4 := by
  refine le_antisymm (Nat.sInf_le ⟨{1, 2, 4}, by decide, isBhSet_one_two_four, rfl⟩) ?_
  refine le_csInf ⟨4, {1, 2, 4}, by decide, isBhSet_one_two_four, rfl⟩ ?_
  rintro n ⟨A, hA, hB, hc⟩
  by_contra! hn
  have hA' : A ⊆ Finset.Icc 1 3 := hA.trans (Finset.Icc_subset_Icc_right (by omega))
  exact not_isBhSet_Icc (Finset.eq_of_subset_of_card_le hA' (by simp [hc]) ▸ hB)

-- The bounds hold at prime powers that are not primes, such as `4`.
private theorem isPrimePow_four : IsPrimePow 4 := Nat.prime_two.isPrimePow.pow two_ne_zero

example : 4 ≤ bhMaxCard 2 15 := le_bhMaxCard_of_isPrimePow le_rfl isPrimePow_four (by norm_num)

example : bhMinLength 3 4 ≤ 63 := bhMinLength_le_of_isPrimePow (by norm_num) isPrimePow_four le_rfl

end MathlibExtTest.Combinatorics.Additive.BhMaxCard
