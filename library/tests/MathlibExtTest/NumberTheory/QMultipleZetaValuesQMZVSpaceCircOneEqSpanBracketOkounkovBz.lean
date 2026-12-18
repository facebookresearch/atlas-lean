/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceCircOneEqSpanBracketOkounkovBz

/-!
# Nonempty-index consequences of the three circular spanning equalities

These examples transfer Bradley–Zhao, bracket and Okounkov series at indices
with two entries, each at least two, to the other spanning families using
`MetaMathlibExt.qMZVSpaceCirc_one_eq_span_bracket_okounkov_bz`.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesQMZVSpaceCircOneEqSpanBracketOkounkovBz

example : bzQMZV [2, 3] ∈ Submodule.span ℚ {f | ∃ k : List ℕ,
    (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = biBracket (k.map fun kᵢ => (kᵢ, 0))} := by
  obtain ⟨hb, _, hz⟩ := qMZVSpaceCirc_one_eq_span_bracket_okounkov_bz
  rw [← hb, hz]
  exact Submodule.subset_span ⟨[2, 3], by simp, rfl⟩

example : biBracket [(3, 0), (2, 0)] ∈ Submodule.span ℚ {f | ∃ k : List ℕ,
    (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = okounkovQMZV k} := by
  obtain ⟨hb, ho, _⟩ := qMZVSpaceCirc_one_eq_span_bracket_okounkov_bz
  rw [← ho, hb]
  exact Submodule.subset_span ⟨[3, 2], by simp, rfl⟩

example : okounkovQMZV [4, 3] ∈ Submodule.span ℚ {f | ∃ k : List ℕ,
    (∀ kᵢ ∈ k, 2 ≤ kᵢ) ∧ f = bzQMZV k} := by
  obtain ⟨_, ho, hz⟩ := qMZVSpaceCirc_one_eq_span_bracket_okounkov_bz
  rw [← hz, ho]
  exact Submodule.subset_span ⟨[4, 3], by simp, rfl⟩

end MathlibExtTest.NumberTheory.QMultipleZetaValuesQMZVSpaceCircOneEqSpanBracketOkounkovBz
