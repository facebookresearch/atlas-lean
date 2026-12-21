/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.TopPlus

open RegularExpression
open MetaMathlibExt.Complexity.NPComplete.MinimumInferredRegularExpressionUnionFree (UnionFree)

private abbrev bit : RegularExpression Bool := char false + char true

private theorem bit_topPlus : TopPlus bit :=
  .plus (.of_unionFree trivial) (.of_unionFree trivial)

-- Union is allowed at the root, but not under a star or inside a concatenation.
example : ¬ TopPlus bit.star := by
  intro h
  cases h with | of_unionFree h => exact h

example : ¬ TopPlus (bit * bit) := by
  intro h
  cases h with | of_unionFree h => exact h.1

-- Concatenation preserves both possible orders but does not introduce the empty word.
example : ∃ t : RegularExpression Bool, TopPlus t ∧ [false, true] ∈ t.matches' ∧
    [true, false] ∈ t.matches' ∧ [] ∉ t.matches' := by
  obtain ⟨t, ht, e⟩ := bit_topPlus.exists_topPlus_mul bit_topPlus
  exact ⟨t, ht, by rw [← e]; decide⟩

-- One union-free witness, after starring, accepts both the empty word
-- and a word with three switches.
example : ∃ s : RegularExpression Bool, UnionFree s ∧ [] ∈ s.star.matches' ∧
    [true, false, true, false] ∈ s.star.matches' := by
  obtain ⟨s, hs, e⟩ := bit_topPlus.exists_unionFree_star
  exact ⟨s, hs, by rw [← e]; decide⟩

-- On the empty alphabet, the finite union for (0 + 1)* is exactly the empty-word language.
example : ∃ rs : List (RegularExpression Empty), (∀ r ∈ rs, UnionFree r) ∧
    (rs.map matches').sum = 1 := by
  obtain ⟨rs, h, e⟩ := exists_list_unionFree ((0 + 1 : RegularExpression Empty).star)
  exact ⟨rs, h, by rw [← e]; simp⟩
