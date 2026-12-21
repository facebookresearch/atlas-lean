/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.GFPCatalanIdentitiesGfpFibBinomialSumEqIntegral

/-!
# Tests for the binomial sum of generalized Fibonacci polynomials as an integral

Two instances with `g(x) ≠ 0`, so that the negative-index terms matter:

* `d = 3`, `g = -2`: here `d(x)² + 4 g(x) = 1 > 0`, the polynomials evaluate to `2 ^ m - 1`
  and `Φ m = 2 ^ m - 1` on `ℤ`; with `n = 3` and `k = 2` the identity evaluates an integral.
* `d = 2`, `g = -1`: here `d(x)² + 4 g(x) = 0`, the polynomials evaluate to `m` and `Φ m = m`;
  the identity gives a closed form of the binomial sum for every `k ≥ 2` and `n ≥ 1`.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.GFPCatalanIdentitiesGfpFibBinomialSumEqIntegral

open MetaMathlibExt Polynomial Finset

/-- With `d = 3` and `g = -2`, the generalized Fibonacci polynomials evaluate to `2 ^ m - 1`. -/
private theorem aeval_gfp_three_neg_two (x : ℝ) (m : ℕ) :
    aeval x (generalizedFibonacciPolynomial 0 1 3 (-2) m) = 2 ^ m - 1 := by
  suffices h : ∀ m : ℕ, aeval x (generalizedFibonacciPolynomial 0 1 3 (-2) m) =
      2 ^ m - 1 ∧ aeval x (generalizedFibonacciPolynomial 0 1 3 (-2) (m + 1)) =
      2 ^ (m + 1) - 1 from (h m).1
  intro m
  induction m with
  | zero => norm_num [map_ofNat]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [generalizedFibonacciPolynomial_add_two, map_add, map_mul, map_mul, ih.1, ih.2]
    norm_num [map_ofNat]
    ring

/-- With `d = 2` and `g = -1`, the generalized Fibonacci polynomials evaluate to `m`. -/
private theorem aeval_gfp_two_neg_one (x : ℝ) (m : ℕ) :
    aeval x (generalizedFibonacciPolynomial 0 1 2 (-1) m) = m := by
  suffices h : ∀ m : ℕ, aeval x (generalizedFibonacciPolynomial 0 1 2 (-1) m) = m ∧
      aeval x (generalizedFibonacciPolynomial 0 1 2 (-1) (m + 1)) = (m + 1 : ℕ) from
    (h m).1
  intro m
  induction m with
  | zero => norm_num [map_ofNat]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [generalizedFibonacciPolynomial_add_two, map_add, map_mul, map_mul, ih.1, ih.2]
    norm_num [map_ofNat]
    ring

-- Distinct roots `2` and `1`: the terms `Φ (-1) = -1/2` and `Φ (-3) = -7/8` enter the sum, which
-- is `7 - 18 - 54 + 189 = 124`, so the identity evaluates the integral.
example : ∫ y in (-2 : ℝ)..2, (y + 3) ^ 2 = 124 / 3 := by
  have h := gfp_fib_binomial_sum_eq_integral 3 (-2) 0 (by norm_num [map_ofNat])
    (by norm_num [map_ofNat])
    (fun m : ℤ => (2 : ℝ) ^ m - 1)
    (fun m => by rw [aeval_gfp_three_neg_two, zpow_natCast])
    (fun m => by
      rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]
      norm_num [map_ofNat]
      ring)
    (k := 2) le_rfl (n := 3) (by norm_num)
  norm_num [sum_range_succ, Nat.choose, map_ofNat] at h
  linarith

-- Repeated root `1`: `Φ m = m` on `ℤ`, and both sides equal `2 ^ n k n`.
example {k : ℝ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), (-1) ^ (n + 1) * (n.choose i : ℝ) * (k + 1) ^ i * (k - 1) ^ (n - i) *
        (-1) ^ i * ((n : ℝ) - 2 * i) = 2 ^ n * k * n := by
  have h := gfp_fib_binomial_sum_eq_integral 2 (-1) 0 (by norm_num [map_ofNat])
    (by norm_num [map_ofNat])
    (fun m : ℤ => (m : ℝ)) (fun m => by rw [aeval_gfp_two_neg_one]; rfl)
    (fun m => by
      norm_num [map_ofNat]
      ring)
    hk hn
  norm_num [map_ofNat] at h
  rw [h]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

end MathlibExtTest.NumberTheory.Recurrences.GFPCatalanIdentitiesGfpFibBinomialSumEqIntegral
