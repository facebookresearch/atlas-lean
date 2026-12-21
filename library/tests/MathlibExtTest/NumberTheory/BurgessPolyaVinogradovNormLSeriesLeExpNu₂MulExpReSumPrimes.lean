/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.LSeries.Dirichlet
import MathlibExt.NumberTheory.BurgessPolyaVinogradovNormLSeriesLeExpNu₂MulExpReSumPrimes

/-!
# Tests for the Dirichlet series bound by its prime sum
-/

open MetaMathlibExt Real

private def constantOne : ArithmeticFunction ℂ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℂ)

private lemma constantOne_apply (n : ℕ) : constantOne n = if n = 0 then 0 else 1 := by
  simp [constantOne, ArithmeticFunction.natCoe_apply, apply_ite]

private lemma constantOne_mul : constantOne.IsCompletelyMultiplicative := by
  intro m n
  by_cases hm : m = 0
  · simp [constantOne_apply, hm]
  by_cases hn : n = 0
  · simp [constantOne_apply, hn]
  simp only [constantOne_apply, ite_eq_right hm, ite_eq_right hn,
    ite_eq_right (mul_ne_zero hm hn), one_mul]

private lemma constantOne_norm (n : ℕ) : ‖constantOne n‖ ≤ 1 := by
  rw [constantOne_apply]
  split <;> simp

example : (∑' p : Nat.Primes, (-log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))) ≤ 0.316 :=
  (norm_LSeries_le_exp_nu₂_mul_exp_re_sum_primes (by simp [constantOne_apply])
    constantOne_mul constantOne_norm).1

example :
    ‖riemannZeta 2‖ ≤ exp 0.316 * exp (∑' p : Nat.Primes, 1 / (p : ℂ) ^ (2 : ℂ)).re := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  obtain ⟨hconst, hseries⟩ :=
    norm_LSeries_le_exp_nu₂_mul_exp_re_sum_primes (by simp [constantOne_apply])
      constantOne_mul constantOne_norm
  have h := hseries 2 hs
  have hζ : LSeries (⇑constantOne) 2 = riemannZeta 2 :=
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  rw [hζ] at h
  have hprime (p : Nat.Primes) : constantOne p = 1 := by
    rw [constantOne_apply, ite_eq_right p.prop.ne_zero]
  simp only [hprime] at h
  exact h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hconst) (exp_pos _).le)
