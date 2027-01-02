/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.NumberTheory.PrimeCounting.ChebyshevFiniteRange.LcmBounds

/-! # Tests for `MathlibExt.NumberTheory.PrimeCounting.ChebyshevFiniteRange.LcmBounds` -/

namespace MathlibExtTest.ChebyshevLcmBounds

open MetaMathlibExt.ChebyshevFiniteRange
open Chebyshev (psi theta)

-- The least common multiples of `1, …, 8`, of `5, 6, 7, 8` and of `1, …, 10`.
example : chunk 2 0 = 840 ∧ chunk 1 4 = 840 ∧ upto 3 10 = 2520 := by decide +kernel

-- The estimate holds on `[8192, 8224)`; the test rejects a wrong least common multiple.
example : test 4 8192 (chunk 12 0) = true ∧ test 4 8192 1 = false := by decide +kernel

-- The test fails on `[2 ^ 10, 2 ^ 11)` and holds on `[2 ^ 11, 2 ^ 12)`.
example : test 9 (2 ^ 10) (chunk 9 0) = false ∧ test 10 (2 ^ 11) (chunk 10 0) = true := by
  decide +kernel

-- At `v = 10 ^ 6`: `|ψ(10 ^ 6) - 10 ^ 6| ≤ 0.75 · 1000`.
example : |psi 1000000 - 1000000| ≤ 750 := by
  have h := abs_psi_sub_floor_le_mul_sqrt (v := (1000000 : ℕ)) (by norm_num) (by norm_num)
  rw [Nat.floor_natCast, show ((1000000 : ℕ) : ℝ) = 1000 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at h
  norm_num at h ⊢
  exact h

-- The left end point `2 ^ 20` and the point `10 ^ 8` of the last interval.
example : 1000 ≤ psi (2 ^ 20) - theta (2 ^ 20) ∧ psi (2 ^ 20) - theta (2 ^ 20) ≤ 1650 :=
  psi_sub_theta_dyadic_bounds 20 1000 1650 (by simp) _ le_rfl (by norm_num)
example : 8000 ≤ psi (10 ^ 8) - theta (10 ^ 8) ∧ psi (10 ^ 8) - theta (10 ^ 8) ≤ 13000 :=
  psi_sub_theta_dyadic_bounds 26 8000 13000 (by simp) _ (by norm_num) (by norm_num)

end MathlibExtTest.ChebyshevLcmBounds
