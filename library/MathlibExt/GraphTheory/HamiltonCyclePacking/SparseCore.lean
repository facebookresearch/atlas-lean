/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Compose

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Degree deviation bounds
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- For `n ≥ 100` and `M > 0`, the two-sided exponential bound at `8 √(M log n)`, multiplied by
`n`, is at most `1 / n³`. -/
theorem sqrt_deviation {n : ℕ} (hn1 : (100 : ℝ) ≤ n) {M : ℝ} (hM : 0 < M) :
    (n : ℝ) * (2 * Real.exp (-((8 * √(M * Real.log n)) ^ 2 / (4 * M)))) ≤ 1 / (n : ℝ) ^ 3 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h1 : (8 * √(M * Real.log n)) ^ 2 / (4 * M) = 16 * Real.log n := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_eq_iff (by positivity)]; ring
  have h2 : Real.exp (-(16 * Real.log n)) = 1 / (n : ℝ) ^ 16 := by
    rw [Real.exp_neg, one_div]
    congr 1
    rw [mul_comm, Real.exp_mul, Real.exp_log hn0]
    norm_cast
  rw [h1, h2]
  have h3 : (n : ℝ) * (2 * (1 / (n : ℝ) ^ 16)) = 2 / (n : ℝ) ^ 12 * (1 / (n : ℝ) ^ 3) := by
    field_simp
  rw [h3]
  have h4 : 2 / (n : ℝ) ^ 12 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc (2 : ℝ) ≤ n := by linarith
      _ = n ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : 0 ≤ 1 / (n : ℝ) ^ 3 := by positivity
  nlinarith

/-- For `n ≥ 100` and `x ≥ 16 log n`, one has `2n exp (-x) ≤ 1 / n³`. -/
theorem large_deviation {n : ℕ} (hn1 : (100 : ℝ) ≤ n) {x : ℝ} (hx : 16 * Real.log n ≤ x) :
    (n : ℝ) * (2 * Real.exp (-x)) ≤ 1 / (n : ℝ) ^ 3 := by
  refine le_trans ?_ (sqrt_deviation hn1 one_pos)
  gcongr
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h1 : (8 * √(1 * Real.log n)) ^ 2 / (4 * 1) = 16 * Real.log n := by
    rw [mul_pow, one_mul, Real.sq_sqrt hl0]; ring
  rw [h1]; exact hx

end MathlibExt.GraphTheory.HamiltonCyclePacking
