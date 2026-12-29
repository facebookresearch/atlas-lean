/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DiophantineApproximation.SqrtCubicEquidistributionSquarePyramidalSquareDistanceMomentAsymptotic

/-! # Tests for the moments of the distance from square pyramidal numbers to squares -/

namespace MathlibExtTest.SqrtCubicEquidistributionSquarePyramidalSquareDistanceMomentAsymptotic

open MetaMathlibExt

/-- The moment asymptotic gives an explicit upper bound for every positive `k`. -/
example (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (squarePyramidalSquareDistance n : ℝ) ^ k ≤
      x ^ (3 / 2 * (k : ℝ) + 1) /
          ((3 : ℝ) ^ ((k : ℝ) / 2) * (3 / 2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) +
        C * x ^ (3 / 2 * (k : ℝ) + 3 / 4) := by
  obtain ⟨C, hC⟩ := squarePyramidalSquareDistance_moment_asymptotic k hk
  exact ⟨C, fun x hx => by linarith [(abs_le.mp (hC x hx)).2]⟩

/-- The moment asymptotic gives an explicit lower bound for every positive `k`. -/
example (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    x ^ (3 / 2 * (k : ℝ) + 1) /
          ((3 : ℝ) ^ ((k : ℝ) / 2) * (3 / 2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) -
        C * x ^ (3 / 2 * (k : ℝ) + 3 / 4) ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (squarePyramidalSquareDistance n : ℝ) ^ k := by
  obtain ⟨C, hC⟩ := squarePyramidalSquareDistance_moment_asymptotic k hk
  exact ⟨C, fun x hx => by linarith [(abs_le.mp (hC x hx)).1]⟩

/-- For the second moment, `x = 1` only sees `a₁ = 0`, so the constant is at least `1 / 36`. -/
example : ∃ C : ℝ, 1 / 36 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (squarePyramidalSquareDistance n : ℝ) ^ 2 -
        x ^ (3 / 2 * ((2 : ℕ) : ℝ) + 1) /
          ((3 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) * (3 / 2 * ((2 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) + 1))| ≤
      C * x ^ (3 / 2 * ((2 : ℕ) : ℝ) + 3 / 4) := by
  obtain ⟨C, hC⟩ := squarePyramidalSquareDistance_moment_asymptotic 2 (by norm_num)
  refine ⟨C, ?_, hC⟩
  have hP : squarePyramidalNumber 1 = 1 := by decide
  have ha : squarePyramidalSquareDistance 1 = 0 := by
    simp [squarePyramidalSquareDistance, hP]
  have h := hC 1 le_rfl
  norm_num [ha] at h
  linarith

/-- The first moment with the exponents evaluated: the error is `O(x^{9/4})`. -/
example : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (squarePyramidalSquareDistance n : ℝ) -
        x ^ (5 / 2 : ℝ) / ((3 : ℝ) ^ (1 / 2 : ℝ) * (5 / 2) * 2)| ≤ C * x ^ (9 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := squarePyramidalSquareDistance_moment_asymptotic 1 le_rfl
  refine ⟨C, fun x hx => ?_⟩
  have h := hC x hx
  norm_num at h
  exact h

end MathlibExtTest.SqrtCubicEquidistributionSquarePyramidalSquareDistanceMomentAsymptotic
