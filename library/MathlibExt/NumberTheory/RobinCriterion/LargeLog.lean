/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.LargeReduction
public import MathlibExt.NumberTheory.RobinCriterion.PrimeInterval
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Robin's inequality under RH for logarithms at least 500000

Assume RH and let `n` be a positive integer with `log n ≥ 500000`. For `y = √(2 log n)` the
reciprocal-square sum over primes in `(y,10y]` is large enough to absorb the upper bound for
the prime-power envelope.
-/

namespace MetaMathlibExt.Robin

private theorem log_comparison {x y : ℝ} (hx : 0 < x) (hy : 1000 ≤ y) (he : y ^ 2 = 2 * x) :
    12 ≤ Real.log x ∧ 1.4 * Real.log (10 * y) ≤ Real.log x := by
  have hy0 : 0 < y := by linarith
  have h := congrArg Real.log he
  rw [Real.log_pow, Real.log_mul (by norm_num) hx.ne'] at h
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 10 ^ 3)
    (show (10 : ℝ) ^ 3 ≤ y by norm_num; exact hy)
  rw [Real.log_pow, Real.log_ten_eq] at hl
  rw [Real.log_mul (by norm_num) hy0.ne', Real.log_ten_eq]
  push_cast at h hl
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9]

private theorem scaled_sum {x y : ℝ} (hx : 500000 ≤ x) (hy : 1000 ≤ y)
    (he : y ^ 2 = 2 * x) :
    (0.1 + 2.1 / Real.sqrt x) * (1 + 1 / Real.log x) <
      0.48 * (∑ p ∈ intervalPrimes y, (p : ℝ)⁻¹ ^ 2) * Real.sqrt x * Real.log x := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  obtain ⟨hl, hlog⟩ := log_comparison hx' hy he
  have hs : 0.7 * y ≤ Real.sqrt x :=
    (Real.le_sqrt (by positivity) hx'.le).mpr (by nlinarith)
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2.1)
    (by norm_num) (show 700 ≤ Real.sqrt x by linarith)
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hl
  have hl' : 0 < Real.log x := by linarith
  let s := ∑ p ∈ intervalPrimes y, (p : ℝ)⁻¹ ^ 2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (0.1 + 2.1 / 700) * (1 + 1 / 12 : ℝ) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    _ < 0.48 * 0.7 * 1.4 * 0.32 := by norm_num
    _ ≤ 0.48 * 0.7 * 1.4 * (s * Real.log (10 * y) * y) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hy').mp (intervalPrimes_lower hy)) (by norm_num)
    _ = 0.48 * s * (0.7 * y) * (1.4 * Real.log (10 * y)) := by ring
    _ ≤ 0.48 * s * Real.sqrt x * Real.log x :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hlog
        (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by positivity)

/-- Under RH the strict Robin inequality holds for every positive integer `n`
with `500000 ≤ log n`. -/
public theorem robin_of_large_log (rh : RiemannHypothesis) {n : ℕ} (hn : 0 < n)
    (h : 500000 ≤ Real.log n) :
    (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  let x := Real.log n
  let y := Real.sqrt (2 * x)
  have hx : 500000 ≤ x := h
  have hx0 : 0 < x := by linarith
  have hy : 1000 ≤ y := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have he : y ^ 2 = 2 * x := Real.sq_sqrt (by positivity)
  refine robin_of_prime_sum rh hn (rfl : Real.log n = x) (by linarith) (intervalPrimes y)
    ?_ (scaled_sum hx hy he)
  intro p hp
  obtain ⟨hp, hl, hu⟩ := (mem_intervalPrimes (by linarith : 0 ≤ y)).mp hp
  exact ⟨hp, hl, hu.trans (by nlinarith)⟩

end MetaMathlibExt.Robin
