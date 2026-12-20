/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinKanekoLagariasExistsBoundMulProdSqLtExpEulerMascheroniMul
import Mathlib.Data.Nat.Prime.Nth

open Real MetaMathlibExt

-- At the upper endpoint the omitted prime is 5, both in the exponential and in the logarithm.
example : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
        exp (meisselMertensConstant - 1 / 5 +
          5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
        ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase 3,
          (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
      exp eulerMascheroniConstant *
        log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) * log 2.51 - log 5) := by
  rw [show (2.51 : ℝ) = 251 / 100 by norm_num]
  simpa only [Nat.reduceSub, Nat.nth_prime_two_eq_five, Nat.cast_ofNat] using
    exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul 3 (by decide) le_rfl
