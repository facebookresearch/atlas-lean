/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinKanekoLagariasLogLogPrimorialDivPrimeGt

/-!
# Tests for the double logarithm of a primorial quotient

These examples apply `MetaMathlibExt.log_log_primorial_div_prime_gt` at the
initial index, at an interior omitted prime, and at the largest permitted
omitted prime. A corollary expresses omission of 2 as subtraction of `log 2`.

Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Lemma 4
(`integers-2026-A86-lem-4`).
-/

namespace MathlibExtTest.NumberTheory.RobinKanekoLagariasLogLogPrimorialDivPrimeGt

open Real

example : log (100 * (log 100 + log (log 100) - 1) * log (251 / 100) - log 2) <
    log (log ((primorial (Nat.nth Nat.Prime 99) : ℝ) / 2)) := by
  simpa [show (99 + 1 : ℝ) = 100 by norm_num] using
    MetaMathlibExt.log_log_primorial_div_prime_gt 99 1 (by decide) (by decide) (by decide)

example : log (151 * (log 151 + log (log 151) - 1) * log (251 / 100) -
    log (Nat.nth Nat.Prime 36)) <
      log (log ((primorial (Nat.nth Nat.Prime 150) : ℝ) / Nat.nth Nat.Prime 36)) := by
  simpa [show (150 + 1 : ℝ) = 151 by norm_num] using
    MetaMathlibExt.log_log_primorial_div_prime_gt 150 37 (by decide) (by decide) (by decide)

example : log (251 * (log 251 + log (log 251) - 1) * log (251 / 100) -
    log (Nat.nth Nat.Prime 250)) <
      log (log ((primorial (Nat.nth Nat.Prime 250) : ℝ) / Nat.nth Nat.Prime 250)) := by
  simpa [show (250 + 1 : ℝ) = 251 by norm_num] using
    MetaMathlibExt.log_log_primorial_div_prime_gt 250 251 (by decide) (by decide) (by decide)

example (k : ℕ) (hk : 99 ≤ k) :
    log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1) * log (251 / 100) - log 2) <
      log (log (primorial (Nat.nth Nat.Prime k) : ℝ) - log 2) := by
  have h := MetaMathlibExt.log_log_primorial_div_prime_gt k 1 hk (by decide) (by omega)
  have hP : (primorial (Nat.nth Nat.Prime k) : ℝ) ≠ 0 := by
    exact_mod_cast primorial_ne_zero (Nat.nth Nat.Prime k)
  simpa only [Nat.sub_self, Nat.nth_prime_zero_eq_two, Nat.cast_ofNat,
    log_div hP (by norm_num : (2 : ℝ) ≠ 0)] using h

end MathlibExtTest.NumberTheory.RobinKanekoLagariasLogLogPrimorialDivPrimeGt
