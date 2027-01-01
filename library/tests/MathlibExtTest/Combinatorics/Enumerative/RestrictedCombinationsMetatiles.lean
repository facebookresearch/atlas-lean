/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RestrictedCombinationsMetatiles

open MetaMathlibExt

-- For `Q = {2}` two combs starting in neighbouring cells interlock, but no third comb joins them.
private theorem metatiles_two : MetatilesHaveAtMostTwoCombs {2} := by
  intro N k P hP a ha b hb c hc hab hbc
  have hsep {s t : ℕ} (hs : s ∈ P) (ht : t ∈ P) : s ≠ t + 2 :=
    (Finset.mem_filter.mp hP).2 s hs t ht 2 (by simp) (by decide)
  have hq : ({2} : Finset ℕ).sup id = 2 := by simp
  by_cases h1 : a + 1 ∈ P
  · refine ⟨a + 4, by omega, ?_, fun s hs h => ?_⟩
    · have := hsep hc ha
      have := hsep hc h1
      omega
    · have := hsep hs ha
      have := hsep hs h1
      omega
  · refine ⟨a + 3, by omega, ?_, fun s hs h => ?_⟩
    · have : b ≠ a + 1 := fun h => h1 (h ▸ hb)
      have := hsep hb ha
      omega
    · have : s ≠ a + 1 := fun h => h1 (h ▸ hs)
      have := hsep hs ha
      omega

-- The explicit parts for `Q = {2}`: the squares, the combs of length 3 and the pairs of length 4.
private theorem total_two (n : ℕ) : restrictedCombinationTotal {2} n =
    Nat.card {c : Composition (n + 2) // ∀ b ∈ c.blocks, b = 1 ∨ b = 3 ∨ b = 4} := by
  have h : restrictedCombinationTotal {2} n = Nat.card {c : Composition (n + 2) //
      ∀ b ∈ c.blocks, b = 1 ∨ b = 3 ∨ ∃ p ∈ Finset.Icc 1 2 \ {2}, b = 3 + p} :=
    (restrictedCombinationTotal_eq_card_compositions_iff_metatiles {2} (by decide)).2
      metatiles_two n
  have hp (b : ℕ) : (∃ p ∈ Finset.Icc 1 2 \ {2}, b = 3 + p) ↔ b = 4 := by
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨p, _, rfl⟩
      omega
    · rintro rfl
      exact ⟨1, by omega, rfl⟩
  simpa only [hp] using h

-- The four subsets of `{1, 2}` match `1 + 1 + 1 + 1`, `1 + 3`, `3 + 1` and `4`.
example : Nat.card {c : Composition (2 + 2) // ∀ b ∈ c.blocks, b = 1 ∨ b = 3 ∨ b = 4} = 4 := by
  rw [← total_two]
  decide

-- For `Q = {3}` three combs can interlock, so no finite set of parts containing `1` works.
example : ¬ ∃ A : Finset ℕ, 1 ∈ A ∧ ∀ n, restrictedCombinationTotal {3} n =
    Nat.card {c : Composition (n + 3) // ∀ b ∈ c.blocks, b ∈ A} := fun h =>
  not_metatilesHaveAtMostTwoCombs_three
    ((restrictedCombinationTotal_eq_card_compositions_iff_metatiles {3} (by decide)).1.mp h)

-- The largest element must be positive: for `Q = ∅` condition (ii) holds and condition (i)
-- fails, since `{1}` has two subsets and `1` has one composition.
example : MetatilesHaveAtMostTwoCombs ∅ ∧
    ¬ ∃ A : Finset ℕ, 1 ∈ A ∧ ∀ n, restrictedCombinationTotal ∅ n =
      Nat.card {c : Composition (n + 0) // ∀ b ∈ c.blocks, b ∈ A} := by
  refine ⟨metatilesHaveAtMostTwoCombs_empty, fun ⟨A, _, hA⟩ => ?_⟩
  have h2 : restrictedCombinationTotal ∅ 1 = 2 := by decide
  have h1 : Nat.card {c : Composition (1 + 0) // ∀ b ∈ c.blocks, b ∈ A} ≤ 1 :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq
      (Nat.card_eq_fintype_card.trans (composition_card 1))
  exact absurd (h2.symm.trans (hA 1)) (by omega)
