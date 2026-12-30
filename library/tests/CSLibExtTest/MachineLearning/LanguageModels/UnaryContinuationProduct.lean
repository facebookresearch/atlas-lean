/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.UnaryContinuationProduct
import Mathlib.Tactic.FieldSimp

/-! # Tests for the product of unary continuation probabilities -/

open Cslib.MachineLearning.LanguageModels MetaMathlibExt.QPochhammer

-- The case `k = 2`, read as an equation for the infinite product.
example :
    ∏' t : ℕ, ((Real.exp ((2 : ℕ) * (t + 1)) / (1 + Real.exp ((2 : ℕ) * (t + 1))) : ℝ) : ℂ) =
      2 / qPochhammerInf (-1) (Real.exp (-(2 : ℕ)) : ℂ) (by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_lt_one_iff.2 (by norm_num)) :=
  (hasProd_exp_div_one_add_exp two_pos).tprod_eq

-- Each factor is `1 / (1 + e^{-k(t+1)})`; here the first factor.
example (k : ℕ) : Real.exp k / (1 + Real.exp k) = (1 + Real.exp (-k))⁻¹ := by
  have h : 0 < Real.exp k := Real.exp_pos _
  rw [Real.exp_neg]
  field_simp
  ring
