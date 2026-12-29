/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Exp.SubsetProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for products over subsets and the exponential -/

namespace MathlibExtTest.Analysis.SpecialFunctions.Exp.SubsetProducts

open SubsetProduct Finset

-- With no index, both sides of the bound are `0`.
example : ∑ T ∈ (∅ : Finset ℕ).powerset.filter (fun T => 2 ≤ T.card), ∏ _i ∈ T, (1 : ℝ) = 0 ∧
    Real.exp (∑ _i ∈ (∅ : Finset ℕ), (1 : ℝ)) - 1 - ∑ _i ∈ (∅ : Finset ℕ), (1 : ℝ) = 0 := by
  simp

-- Two indices with `y = 1`: the only subset with two elements contributes `1`, so that
-- `1 ≤ e ^ 2 - 3`.
example : (1 : ℝ) ≤ Real.exp 2 - 3 := by
  have h := sum_prod_le_exp_sub (univ : Finset (Fin 2)) (fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one)
  have hT : (univ : Finset (Fin 2)).powerset.filter (fun T => 2 ≤ T.card) = {univ} := by
    decide
  rw [hT, sum_singleton, prod_const_one] at h
  norm_num at h
  linarith

-- With `p = 1` the scaled bound is the bound for the `x i` themselves.
example (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ T ∈ s.powerset.filter (fun T => 2 ≤ T.card), ∏ i ∈ T, x i ≤
      Real.exp (∑ i ∈ s, x i) - 1 - ∑ i ∈ s, x i := by
  simpa using sum_prod_div_pow_le s x hx one_pos

end MathlibExtTest.Analysis.SpecialFunctions.Exp.SubsetProducts
