/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GobelNonIntegralityGobelASequenceNotMultiplicativeAtEvenIndex

/-!
# Göbel sign sequences at prime thirteen are not multiplicative

The test applies `MetaMathlibExt.gobelASequence_not_multiplicative_at_even_index` to each
admissible even parameter at prime 13 and bounds the failure index by `2 ≤ m ≤ 5`.
-/

namespace MathlibExtTest.NumberTheory.GobelNonIntegralityGobelASequenceNotMultiplicativeAtEvenIndex

open MetaMathlibExt

private theorem thirteen_cases_have_even_index_failure :
    ∀ l ∈ ({2, 4, 6, 8, 10} : Finset ℕ),
      ∃ a : ℕ → ℤ, IsGobelASequence 13 l a ∧
        ∃ m, 2 ≤ m ∧ m ≤ 5 ∧ a (2 * m) ≠ a 2 * a m := by
  intro l hl
  have hparams : Even l ∧ 2 ≤ l ∧ l ≤ 13 - 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨a, ha, _⟩ := existsUnique_gobelASequence 13 l
    (by decide) (by decide) hparams.1 hparams.2.2
  obtain ⟨m, hm, hmp, hne⟩ := gobelASequence_not_multiplicative_at_even_index 13 l
    (by decide) (by decide) (by decide) hparams.1 hparams.2.1 hparams.2.2 a ha
  refine ⟨a, ha, m, ?_, by omega, hne⟩
  have hm1 : m ≠ 1 := by
    intro hm1
    apply hne
    simp [hm1, ha.2.2.1]
  omega

end MathlibExtTest.NumberTheory.GobelNonIntegralityGobelASequenceNotMultiplicativeAtEvenIndex
