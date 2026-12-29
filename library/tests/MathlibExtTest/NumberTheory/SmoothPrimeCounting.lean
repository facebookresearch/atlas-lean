/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmoothPrimeCounting

/-! # Tests for the smooth prime-counting estimate -/

open Finset MetaMathlibExt

private noncomputable def primeWeight (k : ℕ) : ℝ :=
  let τ := ∑ j ∈ Icc 1 k,
    Real.exp (-((Real.pi / 2) ^ 2 * k * j ^ 3 * Real.sin (k * Real.pi / j) ^ 2))
  Real.exp (-(k * (τ - 2)))

-- At the lower endpoint both possible divisors are genuine, so the weight is exactly one.
example : primeWeight 2 = 1 := by
  have hI : Icc 1 (2 : ℕ) = {1, 2} := by decide
  have hs : Real.sin (2 * Real.pi) = 0 := Real.sin_nat_mul_pi 2
  norm_num [primeWeight, hI, hs, show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi]

-- Stopping at the first composite includes its weight but counts only the primes 2 and 3.
example : 1 < primeWeight 2 + primeWeight 3 + primeWeight 4 ∧
    primeWeight 2 + primeWeight 3 + primeWeight 4 < 3 := by
  have h := primeCountingApprox_abs_sub_lt 4 (by decide)
  change |∑ k ∈ Icc 2 4, primeWeight k - (Nat.primeCounting 4 : ℝ)| < _ at h
  have hI : Icc 2 (4 : ℕ) = {2, 3, 4} := by decide
  have hπ : Nat.primeCounting 4 = 2 := by decide
  rw [hI, hπ, abs_lt] at h
  norm_num at h
  constructor <;> linarith only [h.1, h.2]
