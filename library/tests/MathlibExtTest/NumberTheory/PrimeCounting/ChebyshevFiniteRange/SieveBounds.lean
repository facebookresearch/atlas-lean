/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.NumberTheory.PrimeCounting.ChebyshevFiniteRange.SieveBounds

/-! # Tests for `MathlibExt.NumberTheory.PrimeCounting.ChebyshevFiniteRange.SieveBounds` -/

namespace MathlibExtTest.ChebyshevSieveBounds

open MetaMathlibExt.ChebyshevFiniteRange
open Chebyshev (psi theta)

example : fastLog2 6 1023 = 9 ∧ fastLog2 6 1024 = 10 := by decide +kernel

-- The set bits of `series 3 4` are `0`, `3`, `6` and `9`.
example : series 3 4 = 2 ^ 0 + 2 ^ 3 + 2 ^ 6 + 2 ^ 9 := by decide +kernel

-- Among `11, 13, …, 25` the multiples of `3` are `15` and `21`; `25` is composite too.
example : mark 3 5 8 % 2 ^ 8 = 2 ^ 2 + 2 ^ 5 := by decide +kernel
example : composites 5 8 2 % 2 ^ 8 = 2 ^ 2 + 2 ^ 5 + 2 ^ 7 := by decide +kernel

example : count 3 (1 + 2 ^ 32) = 2 ∧ count 2 (1 + 2 ^ 32) = 1 := by decide +kernel
example : pop 1 0b1011 = 3 := by decide +kernel

-- There are nine primes in `(10, 42]`.
example : 16 - pop 1 (composites 5 16 2 % 2 ^ 16) = 9 := by decide +kernel

-- One step from `10` to `42` with loose end bounds is accepted.
example : test 1 0 0 0 1000000000000 1 (composites 5 16 2) 5 0 0 = true := by decide +kernel

-- It is rejected when an end bound is too tight, and above `2 ^ 20` when the estimate fails.
example : test 1 0 0 0 1 1 (composites 5 16 2) 5 0 0 = false := by decide +kernel
example : test 1 0 0 1000000000000 1000000000000 1 (composites 5 16 2) 5 0 0 = false := by
  decide +kernel
example : test 1 0 0 0 1000000000000 1 0 (2 ^ 19) 0 0 = false := by decide +kernel

-- One step past the primes `1031`, `1033`, `1039`, `1049` and `1051`.
example : 1004 ≤ theta 1056 ∧ theta 1056 ≤ 1065 := by
  have hs : Stage 1024 0 0 1056 (1004 * base) (1065 * base) :=
    grow 15 1 1 seed (by decide +kernel)
  have h := hs.1
  norm_num [within, base] at h
  constructor <;> linarith [h.1, h.2]

-- At `v = 10 ^ 8`: `|ψ(10 ^ 8) - 10 ^ 8| ≤ 0.0015 · 10 ^ 8`.
example : |psi 100000000 - 100000000| ≤ 150000 := by
  have h := abs_psi_sub_floor_le_mul_self (v := (100000000 : ℕ)) (by norm_num) (by norm_num)
  rw [Nat.floor_natCast] at h
  norm_num at h ⊢
  exact h

-- On the finite range the linear bounds imply `0.91 v ≤ θ(v) ≤ 1.11 v`.
example {v : ℝ} (hv : 2 ^ 20 ≤ v) (hu : v < 2 ^ 27) : theta v ≤ 1.11 * v ∧ 0.91 * v ≤ theta v := by
  have h := theta_linear_bounds hv hu
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ 2 ^ 20).trans hv
  constructor <;> linarith [h.1, h.2]

-- At `2 ^ 24` the sieve's end point is sharper than the linear bounds.
example : 0.9996 * 2 ^ 24 ≤ theta (2 ^ 24) ∧ theta (2 ^ 24) ≤ 0.9998 * 2 ^ 24 := by
  have h := theta_two_pow_24_bounds
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

end MathlibExtTest.ChebyshevSieveBounds
