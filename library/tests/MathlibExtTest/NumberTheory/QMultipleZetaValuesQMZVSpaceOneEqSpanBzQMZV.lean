/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceOneEqSpanBzQMZV

/-!
# Tests for the Bradley–Zhao spanning theorem
-/

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesQMZVSpaceOneEqSpanBzQMZV

open MetaMathlibExt PowerSeries

-- The head is admissible even though a later entry equals one.
example : bzQMZV [2, 1, 3] ∈ qMZVSpace 1 := by
  rw [qMZVSpace_one_eq_span_bzQMZV]
  exact Submodule.subset_span ⟨[2, 1, 3], by simp, by simp, rfl⟩

-- The empty index contributes the constant series.
example : (1 : ℚ⟦X⟧) ∈ qMZVSpace 1 := by
  rw [qMZVSpace_one_eq_span_bzQMZV]
  exact Submodule.subset_span ⟨[], by simp, by simp, qMZV_nil.symm⟩

-- The numerator at the head has two degrees and the tail has nonzero constant term.
example : qMZV [(3, Polynomial.X + Polynomial.X ^ 2), (2, 1)] ∈
    Submodule.span ℚ {f | ∃ k : List ℕ,
      (∀ a ∈ k, 1 ≤ a) ∧ (∀ a ∈ k.head?, 2 ≤ a) ∧ f = bzQMZV k} := by
  rw [← qMZVSpace_one_eq_span_bzQMZV]
  apply Submodule.subset_span
  refine ⟨_, ?_, by simp, rfl⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have h := Polynomial.natDegree_add_le
      (Polynomial.X : Polynomial ℚ) (Polynomial.X ^ 2)
    simp only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] at h
    change (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ).natDegree + 1 ≤ 3
    omega
  · simp

end MathlibExtTest.NumberTheory.QMultipleZetaValuesQMZVSpaceOneEqSpanBzQMZV
