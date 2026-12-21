/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinKanekoLagariasProdSuccDivPrimeLe
import Mathlib.Data.Nat.Prime.Nth

namespace MathlibExtTest.NumberTheory.RobinKanekoLagariasProdSuccDivPrimeLe

open Real MetaMathlibExt

-- Omitting the first prime `p₁ = 2`, for every `k`.
example (k : ℕ) :
    ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase 1,
        ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) + 1) / Nat.nth Nat.Prime (ℓ - 1) ≤
      log (Nat.nth Nat.Prime k) *
        exp (meisselMertensConstant - 1 / 2 + 5 / log (Nat.nth Nat.Prime k)) := by
  have h := prod_succ_div_prime_le k 1 le_rfl (by omega)
  simpa [Nat.nth_prime_zero_eq_two] using h

-- Omitting the last prime `p_{k+1}`, for every `k`.
example (k : ℕ) :
    ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase (k + 1),
        ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) + 1) / Nat.nth Nat.Prime (ℓ - 1) ≤
      log (Nat.nth Nat.Prime k) *
        exp (meisselMertensConstant - 1 / (Nat.nth Nat.Prime k : ℝ) +
          5 / log (Nat.nth Nat.Prime k)) := by
  simpa using prod_succ_div_prime_le k (k + 1) (by omega) le_rfl

-- `k = 1`, `j = 2`: the primes are `2, 3` and `3` is omitted, so the product is `3 / 2`.
example : (3 : ℝ) / 2 ≤ log 3 * exp (meisselMertensConstant - 1 / 3 + 5 / log 3) := by
  have h := prod_succ_div_prime_le 1 2 (by norm_num) (by norm_num)
  have hs : (Finset.Icc 1 (1 + 1)).erase 2 = {1} := by decide
  rw [hs, Finset.prod_singleton] at h
  norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three] at h
  exact h

-- `k = 2`, `j = 1`: the primes are `2, 3, 5` and `2` is omitted, so the product is
-- `(4/3)(6/5) = 8/5`.
example : (8 : ℝ) / 5 ≤ log 5 * exp (meisselMertensConstant - 1 / 2 + 5 / log 5) := by
  have h := prod_succ_div_prime_le 2 1 le_rfl (by norm_num)
  have hs : (Finset.Icc 1 (2 + 1)).erase 1 = {2, 3} := by decide
  rw [hs, Finset.prod_pair (by norm_num)] at h
  norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five] at h
  exact h

end MathlibExtTest.NumberTheory.RobinKanekoLagariasProdSuccDivPrimeLe
