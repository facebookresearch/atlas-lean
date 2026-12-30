/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem351
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Basic

/-!
# Tests for strong completeness of polynomial values plus reciprocals
-/

namespace MathlibExtTest.NumberTheory.ErdosProblem351

open MathlibExt.NumberTheory.ErdosProblem351Wanted Polynomial

-- Remove the first two values of the quadratic sequence.
example : ∃ N : ℤ, ∀ m : ℤ, N ≤ m →
    ∃ s : Finset ℚ, (∀ x ∈ s, (∃ n : ℕ, n ≠ 0 ∧ x = 1 / 2 * (n : ℚ) ^ 2 + 1 / n) ∧
      x ≠ 3 / 2 ∧ x ≠ 5 / 2) ∧ s.sum id = m := by
  let p : ℚ[X] := C (1 / 2) * X ^ 2
  have hp : 0 < p.leadingCoeff := by
    norm_num [p, leadingCoeff_mul, leadingCoeff_pow]
  obtain ⟨N, h⟩ := StrongCompletenessQuestion_holds p hp {3 / 2, 5 / 2}
    ((Set.finite_singleton _).insert _)
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨s, hs, he⟩ := h m hm
  refine ⟨s, fun x hx => ?_, he⟩
  obtain ⟨⟨n, hn, rfl⟩, hnot⟩ := hs hx
  exact ⟨⟨n, hn, by simp [p]⟩, by simpa using hnot⟩

-- A constant polynomial gives a strictly decreasing sequence of rationals.
example : ∃ N : ℤ, ∀ m : ℤ, N ≤ m →
    ∃ s : Finset ℚ, (∀ x ∈ s, ∃ n : ℕ, 1 < n ∧ x = 2 / 3 + 1 / (n : ℚ)) ∧
      s.sum id = m := by
  obtain ⟨N, h⟩ := StrongCompletenessQuestion_holds (C (2 / 3))
    (by norm_num) {5 / 3} (Set.finite_singleton _)
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨s, hs, he⟩ := h m hm
  refine ⟨s, fun x hx => ?_, he⟩
  obtain ⟨⟨n, hn, rfl⟩, hnot⟩ := hs hx
  have h₁ : n ≠ 1 := by
    intro heq
    subst n
    norm_num at hnot
  exact ⟨n, by omega, by simp⟩

end MathlibExtTest.NumberTheory.ErdosProblem351
