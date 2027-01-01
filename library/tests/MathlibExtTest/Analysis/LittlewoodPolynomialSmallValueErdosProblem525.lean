/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LittlewoodPolynomialSmallValueErdosProblem525
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.Analysis.LittlewoodPolynomialSmallValueErdosProblem525` -/

namespace MathlibExtTest.LittlewoodPolynomialSmallValueErdosProblem525

open MathlibExt.Analysis.LittlewoodPolynomialSmallValueErdosProblem525Wanted

-- `true` is the coefficient `1`, `false` the coefficient `-1`, and the constant term comes first.
example (z : ℂ) : signPolynomialEval ![true, false, true] z = 1 - z + z ^ 2 := by
  simp [signPolynomialEval, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]

-- Both polynomials `±1` of degree `0` have modulus `1` on the unit circle: the bound `1 ≤ |f|` is
-- not strict.
example : {ε : Fin (0 + 1) → Bool | ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖signPolynomialEval ε z‖}.ncard = 2 := by
  have h : {ε : Fin (0 + 1) → Bool | ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖signPolynomialEval ε z‖} =
      Set.univ := by
    refine Set.eq_univ_of_forall fun ε z _ => ?_
    cases h : ε 0 <;> simp [signPolynomialEval, h]
  rw [h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp

-- Every polynomial `±1 ± z` of degree `1` vanishes at `1` or at `-1`, so none is exceptional.
example : {ε : Fin (1 + 1) → Bool | ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖signPolynomialEval ε z‖}.ncard = 0 := by
  have h : {ε : Fin (1 + 1) → Bool | ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖signPolynomialEval ε z‖} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ε h => ?_
    have h1 := h 1 (by simp)
    have h2 := h (-1) (by simp)
    simp only [signPolynomialEval, Fin.sum_univ_succ, Fin.sum_univ_zero] at h1 h2
    cases h3 : ε 0 <;> cases h4 : ε 1
    · norm_num [h3, h4] at h2
    · norm_num [h3, h4] at h1
    · norm_num [h3, h4] at h1
    · norm_num [h3, h4] at h2
  rw [h, Set.ncard_empty]

-- For all large degrees, fewer than one in a hundred of the polynomials are exceptional.
example : ∀ᶠ n : ℕ in Filter.atTop,
    ({ε : Fin (n + 1) → Bool | ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖signPolynomialEval ε z‖}.ncard : ℝ) <
      2 ^ (n + 1) / 100 := by
  filter_upwards [almostAllSignPolynomialsSmallOnCircle_holds.eventually_lt_const
    (show (0 : ℝ) < 1 / 50 by norm_num)] with n hn
  rw [div_lt_iff₀ (by positivity)] at hn
  rw [pow_succ]
  linarith

end MathlibExtTest.LittlewoodPolynomialSmallValueErdosProblem525
