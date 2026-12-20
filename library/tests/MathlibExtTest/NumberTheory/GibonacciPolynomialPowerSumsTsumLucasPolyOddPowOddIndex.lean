/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyOddPowOddIndex

/-!
# Tests for odd-power sums with odd-index Lucas polynomial denominators

At `x = 1`, the odd-`k` branch at `k = 1` with `m = 0` and `m = 1` sums to `1 / 3` and
`1 / 27`, and the even-`k` branch at `k = 2` with `m = 0` and `m = 1` sums to `1 / 4` and
`13 / 64`. The direct examples evaluate the first summands from the public recurrence: the
first two odd-branch terms against the expected total minus the uncanceled tail, and the
first even-branch term on its own.
-/

namespace MathlibExtTest.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyOddPowOddIndex

open MetaMathlibExt Polynomial

local notation "F" => fun i : ℕ ↦ aeval (1 : ℝ) (generalizedFibonacciPolynomial 0 1 X 1 i)
local notation "L" => fun i : ℕ ↦ aeval (1 : ℝ) (generalizedFibonacciPolynomial 2 X X 1 i)

-- Centers 3 and 5: the surviving tail is at Lucas index 6, where the value is 18.
example : L 3 / (L 3 ^ 2 + 5) + L 5 / (L 5 ^ 2 + 5) = 1 / 3 - 1 / 18 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

-- Center 3: the first summand of the even-`k` sum at `k = 2`, `m = 0`.
example : F 3 / (L 3 ^ 2 - 5) = 2 / 11 := by
  norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]

example : ∑' n : ℕ, L (2 * n + 3) / (L (2 * n + 3) ^ 2 + 5) = 1 / 3 := by
  have ho : Odd (1 : ℕ) := by decide
  have h := (tsum_lucasPoly_odd_pow_odd_index (k := 1) (by norm_num : 0 < (1 : ℝ))
    (by decide) 0).1 ho
  have hindex (n : ℕ) : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  norm_num [ho, Finset.sum_range_succ, Finset.sum_range_zero, hindex,
    generalizedFibonacciPolynomial_add_two, map_ofNat] at h ⊢
  exact h

example : ∑' n : ℕ, F (2 * n + 3) / (L (2 * n + 3) ^ 2 - 5) = 1 / 4 := by
  have h := (tsum_lucasPoly_odd_pow_odd_index (k := 2) (by norm_num : 0 < (1 : ℝ))
    (by decide) 0).2 (by decide)
  have he : ¬ Odd (2 : ℕ) := by decide
  have hindex (n : ℕ) : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h
  norm_num [he, Finset.sum_range_succ, Finset.sum_range_zero, hindex,
    generalizedFibonacciPolynomial_add_two, map_ofNat] at h ⊢
  exact h

example : ∑' n : ℕ, (4 * L (6 * n + 9) + 3 * L (2 * n + 3)) / (L (2 * n + 3) ^ 2 + 5) ^ 3
    = 1 / 27 := by
  have ho : Odd (1 : ℕ) := by decide
  have h := (tsum_lucasPoly_odd_pow_odd_index (k := 1) (by norm_num : 0 < (1 : ℝ))
    (by decide) 1).1 ho
  have hindex (n : ℕ) : (2 * n + 3) * 3 = 6 * n + 9 := by omega
  have hindex' (n : ℕ) : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  have eL1 : aeval (1 : ℝ) (generalizedFibonacciPolynomial 2 X X 1 1) = 1 := by
    norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]
  have eL2 : aeval (1 : ℝ) (generalizedFibonacciPolynomial 2 X X 1 2) = 3 := by
    norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]
  have eL3 : aeval (1 : ℝ) (generalizedFibonacciPolynomial 2 X X 1 3) = 4 := by
    norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]
  norm_num [ho, Finset.sum_range_succ, Finset.sum_range_zero, hindex, hindex', eL1, eL2,
    eL3, mul_comm (L _) (4 : ℝ), -generalizedFibonacciPolynomial_add_two] at h ⊢
  exact h

example : ∑' n : ℕ, (8 * F (6 * n + 9) - 3 * F (2 * n + 3)) / (L (2 * n + 3) ^ 2 - 5) ^ 3
    = 13 / 64 := by
  have h := (tsum_lucasPoly_odd_pow_odd_index (k := 2) (by norm_num : 0 < (1 : ℝ))
    (by decide) 1).2 (by decide)
  have he : ¬ Odd (2 : ℕ) := by decide
  have hindex (n : ℕ) : (2 * n + 3) * 3 = 6 * n + 9 := by omega
  have hindex' (n : ℕ) : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  have eF2 : aeval (1 : ℝ) (generalizedFibonacciPolynomial 0 1 X 1 2) = 1 := by
    norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]
  have eF6 : aeval (1 : ℝ) (generalizedFibonacciPolynomial 0 1 X 1 6) = 8 := by
    norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]
  have eL1 : aeval (1 : ℝ) (generalizedFibonacciPolynomial 2 X X 1 1) = 1 := by
    norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]
  have eL3 : aeval (1 : ℝ) (generalizedFibonacciPolynomial 2 X X 1 3) = 4 := by
    norm_num [generalizedFibonacciPolynomial_add_two, map_ofNat]
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h
  norm_num [he, Finset.sum_range_succ, Finset.sum_range_zero, hindex, hindex', eF2, eF6, eL1,
    eL3, mul_comm (F _) (8 : ℝ), ← sub_eq_add_neg,
    -generalizedFibonacciPolynomial_add_two] at h ⊢
  exact h

end MathlibExtTest.NumberTheory.GibonacciPolynomialPowerSumsTsumLucasPolyOddPowOddIndex
