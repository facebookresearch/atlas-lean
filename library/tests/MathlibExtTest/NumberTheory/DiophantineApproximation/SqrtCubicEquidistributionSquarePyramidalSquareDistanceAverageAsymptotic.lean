/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DiophantineApproximation.SqrtCubicEquidistributionSquarePyramidalSquareDistanceAverageAsymptotic

/-! # Tests for the average square pyramidal square distance

The bound applies with one constant to both integral and nonintegral endpoints.
-/

open MetaMathlibExt

example : ∃ C : ℝ,
    |(1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 2, (squarePyramidalSquareDistance n : ℝ) -
        (2 : ℝ) ^ (3 / 2 : ℝ) / (5 * Real.sqrt 3)| ≤ C * (2 : ℝ) ^ (5 / 4 : ℝ) ∧
    |(2 / 5 : ℝ) * ∑ n ∈ Finset.Icc 1 2, (squarePyramidalSquareDistance n : ℝ) -
        (5 / 2 : ℝ) ^ (3 / 2 : ℝ) / (5 * Real.sqrt 3)| ≤
      C * (5 / 2 : ℝ) ^ (5 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := squarePyramidalSquareDistance_average_asymptotic
  refine ⟨C, ?_, ?_⟩
  · simpa using hC 2 (by norm_num)
  · have hfl : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    have h := hC (5 / 2) (by norm_num)
    rw [hfl, show (1 : ℝ) / (5 / 2) = 2 / 5 by norm_num] at h
    exact h

example : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |(1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (squarePyramidalSquareDistance n : ℝ) -
        (N : ℝ) ^ (3 / 2 : ℝ) / (5 * Real.sqrt 3)| ≤
      C * (N : ℝ) ^ (5 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := squarePyramidalSquareDistance_average_asymptotic
  refine ⟨C, fun N hN => ?_⟩
  simpa using hC N (by exact_mod_cast hN)

/-- Two-sided form: the average lies within `C x^{5/4}` of `x^{3/2} / (5√3)`. -/
example : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    x ^ (3 / 2 : ℝ) / (5 * Real.sqrt 3) - C * x ^ (5 / 4 : ℝ) ≤
        (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (squarePyramidalSquareDistance n : ℝ) ∧
      (1 / x) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (squarePyramidalSquareDistance n : ℝ) ≤
        x ^ (3 / 2 : ℝ) / (5 * Real.sqrt 3) + C * x ^ (5 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := squarePyramidalSquareDistance_average_asymptotic
  refine ⟨C, fun x hx => ?_⟩
  have h := abs_le.mp (hC x hx)
  constructor <;> linarith [h.1, h.2]
