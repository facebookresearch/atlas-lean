/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.ParametricThreeAdicEulerDissection
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- At p = 1 the denominator drops out and the two nonzero residue classes remain.
example (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1) :
    ∏' j : ℕ, ((∏' k : ℕ, (1 - q ^ 3 ^ j * (q ^ 3 ^ (j + 1)) ^ k)) *
      (∏' k : ℕ, (1 - q ^ (2 * 3 ^ j) * (q ^ 3 ^ (j + 1)) ^ k))) =
      ∏' k : ℕ, (1 - q * q ^ k) := by
  simpa only [sub_self, Real.rpow_zero, div_one, one_pow, Real.rpow_one] using
    tprod_qPochhammer_threeAdic_parametric q 1 h₀ h₁

-- A negative weight alternates between the quotient and its reciprocal.
example (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1) :
    ∏' j : ℕ, ((∏' k : ℕ, (1 - q ^ 3 ^ j * (q ^ 3 ^ (j + 1)) ^ k)) *
        (∏' k : ℕ, (1 - q ^ (2 * 3 ^ j) * (q ^ 3 ^ (j + 1)) ^ k)) /
        (∏' k : ℕ, (1 - q ^ 3 ^ (j + 1) * (q ^ 3 ^ (j + 1)) ^ k)) ^ (-2 : ℝ)) ^ ((-1 : ℝ) ^ j) =
      ∏' k : ℕ, (1 - q * q ^ k) := by
  simpa only [show (-1 : ℝ) - 1 = -2 by norm_num] using
    tprod_qPochhammer_threeAdic_parametric q (-1) h₀ h₁

-- With p = 2 the next Euler product appears to the first power in the denominator.
example (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1) :
    ∏' j : ℕ, ((∏' k : ℕ, (1 - q ^ 3 ^ j * (q ^ 3 ^ (j + 1)) ^ k)) *
        (∏' k : ℕ, (1 - q ^ (2 * 3 ^ j) * (q ^ 3 ^ (j + 1)) ^ k)) /
        (∏' k : ℕ, (1 - q ^ 3 ^ (j + 1) * (q ^ 3 ^ (j + 1)) ^ k))) ^ ((2 : ℝ) ^ j) =
      ∏' k : ℕ, (1 - q * q ^ k) := by
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
    tprod_qPochhammer_threeAdic_parametric q 2 h₀ h₁
