/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ThickBhSetsPrimeSquareRH

open MetaMathlibExt

example (hRH : RiemannHypothesis) :
    ∃ p : ℕ, p.Prime ∧ (2 : ℝ) ^ 2 < p ∧
      (p : ℝ) < (2 + (1 + 1 / Real.log 2) ^ 2 * Real.log 2) ^ 2 := by
  simpa only [Nat.cast_ofNat] using exists_prime_between_sq_of_RH hRH 2 le_rfl

example (hRH : RiemannHypothesis) :
    ∃ p : ℕ, p.Prime ∧ (1024 : ℝ) ^ 2 < p ∧
      (p : ℝ) < (1024 + (1 + 1 / Real.log 1024) ^ 2 * Real.log 1024) ^ 2 := by
  simpa only [Nat.cast_ofNat] using exists_prime_between_sq_of_RH hRH 1024 (by decide)
