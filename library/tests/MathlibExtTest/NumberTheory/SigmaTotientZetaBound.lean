/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SigmaTotientZetaBound
import Mathlib.Tactic

-- At two the normalized product equals three quarters.
example : 6 / Real.pi ^ 2 < 3 / 4 := by
  have H := (Nat.sigma_mul_totient_ratio_bounds (n := 2) (by decide)).1
  have hσ : ArithmeticFunction.sigma 1 2 = 3 := by decide +kernel
  simpa [hσ, show (2 : ℝ) ^ 2 = 4 by norm_num] using H

-- The strict upper bound cannot include n=1.
example : (ArithmeticFunction.sigma 1 1 : ℝ) * Nat.totient 1 / (1 : ℝ) ^ 2 = 1 := by simp
