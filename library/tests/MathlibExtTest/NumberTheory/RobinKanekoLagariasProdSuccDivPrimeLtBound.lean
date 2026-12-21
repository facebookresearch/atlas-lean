/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinKanekoLagariasProdSuccDivPrimeLtBound

/-!
# Tests for the prime product bound

The examples omit the first and the last prime at the minimum admissible length.
-/

open MetaMathlibExt Real

example :
    ∏ ℓ ∈ Finset.Icc 2 7, ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) + 1) / Nat.nth Nat.Prime (ℓ - 1) <
      log (7 * (log 7 + log (log 7))) *
        exp (meisselMertensConstant - 1 / 2 + 5 / log (7 * (log 7 + log (log 7) - 1))) := by
  have h : (Finset.Icc 1 7 : Finset ℕ).erase 1 = Finset.Icc 2 7 := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  simpa [h, Nat.nth_prime_zero_eq_two, show (6 : ℝ) + 1 = 7 by norm_num] using
    prod_succ_div_prime_lt_bound 6 1 (by decide) (by decide) (by decide)

example :
    ∏ ℓ ∈ Finset.Icc 1 6, ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) + 1) / Nat.nth Nat.Prime (ℓ - 1) <
      log (7 * (log 7 + log (log 7))) *
        exp (meisselMertensConstant - 1 / (Nat.nth Nat.Prime 6 : ℝ) +
          5 / log (7 * (log 7 + log (log 7) - 1))) := by
  have h : (Finset.Icc 1 7 : Finset ℕ).erase 7 = Finset.Icc 1 6 := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  simpa [h, show (6 : ℝ) + 1 = 7 by norm_num] using
    prod_succ_div_prime_lt_bound 6 7 (by decide) (by decide) (by decide)
