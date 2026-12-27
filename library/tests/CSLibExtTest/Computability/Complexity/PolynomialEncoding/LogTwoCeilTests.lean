/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-! Regression tests for computing `⌈M ln 2⌉` in polynomial time. -/

open Cslib.Complexity.PolynomialEncoding

-- Two terms of the series: `1/2 + 1/8 = 10/16`.
example : lnTwoApprox 2 = (4, 10, 16) := rfl

example : logTwoBits 1 = 27002 := rfl

-- The ceiling formula specializes at `M = 3`.
example : ⌈(3 : ℝ) * Real.log 2⌉₊ =
    3 * (lnTwoApprox (logTwoBits 3)).2.1 / (lnTwoApprox (logTwoBits 3)).2.2 + 1 :=
  ceil_mul_log_two_eq 3 (by norm_num)

-- The ceiling of `n ln 2` for the length `n ≥ 1` of a nonempty prefix.
example : PolyRaw (fun x : List Bool => ⌈((x.length + 1 : ℕ) : ℝ) * Real.log 2⌉₊) :=
  PolyRaw.ceil_mul_log_two (PolyRaw.comp PolyRaw.length PolyRaw.succ)
    (Polynomial.X + 1) (fun x => by
      have := PolyRaw.length_le_encode_list x
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega) (fun _ => by omega)
