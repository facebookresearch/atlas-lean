/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CodeGuessingFeedback
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for finding a code with two kinds of feedback

* `two_two`: two digits with two values each: trying the codes one after the other needs
  `5/2` attempts on average (twice the sum is `20`), raising the first wrong digit needs `2`
  (twice the sum is `16`), and the four codes are found after `1, 2, 2, 3` attempts.
* `two_two_bounds`: with two digits and two values, every strategy needs twice the sum at least
  `20` with the outcome only and at least `16` with the first wrong digit.
* `no_digit`: with no digit there is one code, found at the first attempt by every strategy.
* `one_value`: with one value per digit there is one code, and both lower bounds on the average
  equal `1`.
* `no_value_no_digit`: with no value and no digit the first-wrong-digit bound on twice the sum is
  `2`.
* `ten_four`: with ten values and four digits, `5000.5` attempts on average against `19`.
-/

open Finset MathlibExt.Combinatorics.Enumerative.CodeGuessingFeedback

namespace MathlibExtTest.Combinatorics.Enumerative.CodeGuessingFeedback

theorem two_two :
    2 * ∑ x : Code 2 2, attempts listStrategy outcome x = 20 ∧
      2 * ∑ x : Code 2 2, attempts stepStrategy firstWrong x = 16 ∧
      attempts stepStrategy firstWrong (![0, 0] : Code 2 2) = 1 ∧
      attempts stepStrategy firstWrong (![1, 0] : Code 2 2) = 2 ∧
      attempts stepStrategy firstWrong (![0, 1] : Code 2 2) = 2 ∧
      attempts stepStrategy firstWrong (![1, 1] : Code 2 2) = 3 := by
  have h1 := listStrategy_attempts (A := 2) (H := 2)
  obtain ⟨h2, h3⟩ := stepStrategy_attempts (A := 2) (H := 2)
  refine ⟨by rw [h1]; norm_num, by rw [h3]; norm_num, ?_, ?_, ?_, ?_⟩ <;>
    rw [h2] <;> simp [Fin.sum_univ_two]

theorem two_two_bounds (σ : List Bool → Code 2 2) (τ : List (Option (Fin 2)) → Code 2 2) :
    20 ≤ 2 * ∑ x, attempts σ outcome x ∧ 16 ≤ 2 * ∑ x, attempts τ firstWrong x := by
  have h1 := outcome_lower_bound σ
  have h2 := firstWrong_lower_bound τ
  norm_num at h1 h2
  exact ⟨h1, h2⟩

theorem no_digit (A : ℕ) (σ : List Bool → Code A 0) (x : Code A 0) :
    attempts σ outcome x = 1 := by
  have hx : ∃ t, attempt σ outcome x t = x := ⟨0, Subsingleton.elim _ _⟩
  have hfind : Nat.find hx = 0 := (Nat.find_eq_zero hx).mpr (Subsingleton.elim _ _)
  simp [attempts, hx, hfind]

theorem one_value (H : ℕ) (σ : List Bool → Code 1 H) (τ : List (Option (Fin H)) → Code 1 H) :
    2 ≤ 2 * ∑ x, attempts σ outcome x ∧ 2 ≤ 2 * ∑ x, attempts τ firstWrong x ∧
      2 * ∑ x : Code 1 H, attempts stepStrategy firstWrong x = 2 := by
  have h1 := outcome_lower_bound σ
  have h2 := firstWrong_lower_bound τ
  have h3 := (stepStrategy_attempts (A := 1) (H := H)).2
  simp only [one_pow, Nat.sub_self, mul_zero, add_zero, one_mul] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem no_value_no_digit (τ : List (Option (Fin 0)) → Code 0 0) :
    2 ≤ 2 * ∑ x, attempts τ firstWrong x := by
  have h := firstWrong_lower_bound τ
  simp only [pow_zero, zero_mul, add_zero] at h
  exact h

theorem ten_four :
    2 * ∑ x : Code 10 4, attempts listStrategy outcome x = 100010000 ∧
      2 * ∑ x : Code 10 4, attempts stepStrategy firstWrong x = 380000 := by
  have h1 := listStrategy_attempts (A := 10) (H := 4)
  have h2 := (stepStrategy_attempts (A := 10) (H := 4)).2
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

end MathlibExtTest.Combinatorics.Enumerative.CodeGuessingFeedback
