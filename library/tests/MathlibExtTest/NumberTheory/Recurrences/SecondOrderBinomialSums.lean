/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.Recurrences.SecondOrderBinomialSums

/-! # Tests for `MathlibExt.NumberTheory.Recurrences.SecondOrderBinomialSums` -/

namespace MathlibExtTest.NumberTheory.Recurrences.SecondOrderBinomialSums

open Finset MetaMathlibExt

-- Positive: at `p = 1`, `n = 1`, `m = 1`, the shifted Catalan convolution gives `4`.
example :
    ∑ k ∈ range (1 + 1),
        (catalan (1 - k + 1) * catalan (k + 1) : ℚ) *
          lucasU ⟨1, -1, by decide⟩ k * lucasV ⟨1, -1, by decide⟩ (1 - k) = 4 := by
  rw [lucasU_lucasV_sum_catalan_shifted 1 1 1 (by decide)]
  have hc : (1 : ℕ).choose 1 = 1 := by decide
  norm_num [hc, catalan_three, lucasU]

-- Positive: at `n = 0`, the shifted Catalan sum vanishes for every `p` and `m > 0`.
example (p : ℤ) (m : ℕ) (hm : 0 < m) :
    ∑ k ∈ range (0 + 1),
        (catalan (0 - k + m) * catalan (k + m) : ℚ) *
          lucasU ⟨p, -1, by decide⟩ k * lucasV ⟨p, -1, by decide⟩ (0 - k) = 0 := by
  rw [lucasU_lucasV_sum_catalan_shifted p 0 m hm]
  simp [lucasU]

-- Positive: for `p = 1`, the shifted Catalan convolution specializes to Fibonacci and Lucas
-- numbers.
example (n m : ℕ) (hm : 0 < m) :
    ∑ k ∈ range (n + 1),
        (catalan (n - k + m) * catalan (k + m) : ℚ) *
          ((Nat.fib k : ℤ) : ℚ) * ((lucasNumber (n - k) : ℤ) : ℚ) =
      2 * ((2 * m - 1).choose m : ℚ) *
          (((n + m + 2) * (n + 1) : ℚ) / ((n + 2 * m + 1) * (n + 2 * m + 2))) *
        catalan (n + m + 1) * ((Nat.fib n : ℤ) : ℚ) := by
  simp only [← lucasU_fibonacciLucasParams, ← lucasV_fibonacciLucasParams]
  exact lucasU_lucasV_sum_catalan_shifted 1 n m hm

-- Negative: the hypothesis `0 < m` is essential; at `m = 0`, `p = 1`, `n = 1` the sum is `2`
-- while the printed right-hand side is `4`.
example :
    ∑ k ∈ range (1 + 1),
        (catalan (1 - k + 0) * catalan (k + 0) : ℚ) *
          lucasU ⟨1, -1, by decide⟩ k * lucasV ⟨1, -1, by decide⟩ (1 - k) ≠
      2 * ((2 * 0 - 1).choose 0 : ℚ) *
          (((1 + 0 + 2) * (1 + 1) : ℚ) / ((1 + 2 * 0 + 1) * (1 + 2 * 0 + 2))) *
        catalan (1 + 0 + 1) * lucasU ⟨1, -1, by decide⟩ 1 := by
  have hc0 : (0 : ℕ).choose 0 = 1 := by decide
  norm_num [sum_range_succ, hc0, catalan_two, lucasU, lucasV]

-- Positive: at `p = 1`, `n = 1`, both the alternating sum and the closed form evaluate to `-10`.
example :
    (∑ k ∈ range (2 * 1 + 1),
        ((2 * 1).choose k * (4 * 1).choose (2 * k) : ℚ) * (-1) ^ k *
          lucasU ⟨1, -1, by decide⟩ k * lucasV ⟨1, -1, by decide⟩ (2 * 1 - k)) = -10 ∧
      (-1) ^ 1 * ((6 * 1).choose (2 * 1) * (2 * 1).choose 1 : ℚ) / (3 * 1).choose 1 *
        lucasU ⟨1, -1, by decide⟩ (2 * 1) = -10 := by
  have h62 : (6 : ℕ).choose 2 = 15 := by decide
  have h31 : (3 : ℕ).choose 1 = 3 := by decide
  have h21 : (2 : ℕ).choose 1 = 2 := by decide
  constructor
  · rw [lucasU_lucasV_sum_choose_four_n_even_alternating]
    norm_num [h62, h31, h21, lucasU]
  · norm_num [h62, h31, h21, lucasU]

-- Positive: at `p = 2`, `n = 1` (Pell parameters), the alternating sum evaluates to `-20`.
example :
    ∑ k ∈ range (2 * 1 + 1),
        ((2 * 1).choose k * (4 * 1).choose (2 * k) : ℚ) * (-1) ^ k *
          lucasU ⟨2, -1, by decide⟩ k * lucasV ⟨2, -1, by decide⟩ (2 * 1 - k) = -20 := by
  rw [lucasU_lucasV_sum_choose_four_n_even_alternating]
  have h62 : (6 : ℕ).choose 2 = 15 := by decide
  have h31 : (3 : ℕ).choose 1 = 3 := by decide
  have h21 : (2 : ℕ).choose 1 = 2 := by decide
  norm_num [h62, h31, h21, lucasU]

-- Positive: at `n = 0`, the alternating sum vanishes for every integer parameter `p`.
example (p : ℤ) :
    ∑ k ∈ range (2 * 0 + 1),
        ((2 * 0).choose k * (4 * 0).choose (2 * k) : ℚ) * (-1) ^ k *
          lucasU ⟨p, -1, by decide⟩ k * lucasV ⟨p, -1, by decide⟩ (2 * 0 - k) = 0 := by
  rw [lucasU_lucasV_sum_choose_four_n_even_alternating]
  simp [lucasU]

-- Negative: dropping the alternating sign `(-1)^k` breaks the identity at `p = 1`, `n = 1`.
example :
    ∑ k ∈ range (2 * 1 + 1),
        ((2 * 1).choose k * (4 * 1).choose (2 * k) : ℚ) *
          lucasU ⟨1, -1, by decide⟩ k * lucasV ⟨1, -1, by decide⟩ (2 * 1 - k) ≠
      (-1) ^ 1 * ((6 * 1).choose (2 * 1) * (2 * 1).choose 1 : ℚ) / (3 * 1).choose 1 *
        lucasU ⟨1, -1, by decide⟩ (2 * 1) := by
  have h62 : (6 : ℕ).choose 2 = 15 := by decide
  have h42 : (4 : ℕ).choose 2 = 6 := by decide
  have h31 : (3 : ℕ).choose 1 = 3 := by decide
  have h21 : (2 : ℕ).choose 1 = 2 := by decide
  norm_num [sum_range_succ, Nat.choose_zero_right, Nat.choose_self, h62, h42, h31, h21,
    lucasU, lucasV]

end MathlibExtTest.NumberTheory.Recurrences.SecondOrderBinomialSums
