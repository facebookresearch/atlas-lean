/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ContinuedFractionNegation
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith

open GenContFract (of)
open Real
open Int (fract fract_pos floor_eq_iff floor_add_one)

private theorem first_den {x : ℝ} (hx : fract x ≠ 0) :
    (of x).partDens.get? 0 = some (⌊(fract x)⁻¹⌋ : ℝ) :=
  GenContFract.partDen_eq_s_b (GenContFract.of_s_head hx)

-- The golden ratio has second digit one: negation removes a digit.
example (n : ℕ) : (of (-goldenRatio)).partDens.get? (n + 1) =
    (of goldenRatio).partDens.get? (n + 2) := by
  have hfl : ⌊goldenRatio⌋ = 1 := by
    apply floor_eq_iff.mpr
    push_cast
    exact ⟨one_lt_goldenRatio.le, by linarith [goldenRatio_lt_two]⟩
  have hf := (fract_pos.mpr (goldenRatio_irrational.ne_int _)).ne'
  have he : (fract goldenRatio)⁻¹ = goldenRatio := by
    apply inv_eq_of_mul_eq_one_right
    rw [fract, hfl]; push_cast; nlinarith [goldenRatio_sq]
  have hden : (of goldenRatio).partDens.get? 0 = some 1 := by
    rw [first_den hf, he, hfl]; simp
  exact ((GenContFract.of_neg_digits goldenRatio_irrational).2.2 hden).2 n

-- For √2 the second digit is two, so negation inserts a digit.
example (n : ℕ) : (of (-sqrt 2)).partDens.get? (n + 2) = (of (sqrt 2)).partDens.get? (n + 1) := by
  have h : Irrational (sqrt 2) := by simpa using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 2)
  have hf : fract (sqrt 2) ≠ 0 := (fract_pos.mpr (h.ne_int _)).ne'
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hfl : ⌊sqrt 2⌋ = 1 := by
    apply floor_eq_iff.mpr
    push_cast; constructor <;> nlinarith [Real.sqrt_nonneg 2]
  have he : (fract (sqrt 2))⁻¹ = sqrt 2 + 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [fract, hfl]; push_cast; nlinarith
  have hden : (of (sqrt 2)).partDens.get? 0 = some 2 := by
    rw [first_den hf, he, floor_add_one, hfl]; norm_num
  exact ((GenContFract.of_neg_digits h).2.1 2 hden le_rfl).2.2 n
