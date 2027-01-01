/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ChebyshevSignChange
import MathlibExt.NumberTheory.ChebyshevSignChange.LogDerivative
import MathlibExt.NumberTheory.ChebyshevSignChange.Growth

open MathlibExt.NumberTheory.ChebyshevRace

example : chi (2 : ℕ) = 0 := by rw [chi_nat]; norm_num
example : chi (3 : ℕ) = -1 := by rw [chi_nat]; norm_num
example : chi (5 : ℕ) = 1 := by rw [chi_nat]; norm_num
example : chi.conductor = 4 := chi_primitive
example : chi.LFunction ((1 / 2 : ℝ) : ℂ) ≠ 0 := beta_ne_zero (by norm_num)

example : AnalyticAt ℂ eulerRemainder (1 / 2 + Complex.I) := by
  apply eulerRemainder_analytic
  norm_num

example : Complex.exp (2 * primeSum 2 + eulerRemainder 2) *
    DirichletCharacter.LFunctionTrivChar 4 (2 * 2) = chi.LFunction 2 ^ 2 :=
  beta_square (by norm_num)

example : excess 3 = 1 := by
  unfold excess
  rw [show Nat.primeCountingMod 3 4 3 = 1 by decide, show Nat.primeCountingMod 3 4 1 = 0 by decide]
  norm_num

example : 0 ≤ coeff 3 := coeff_nonneg 3

example : completed 0 ≠ 0 := completed_zero_ne

-- The two assumptions together would bound an unbounded logarithmic derivative.
example : ¬ ((∀ z : ℂ, completed z = 0 → z.re = 0) ∧ NonnegativeForms weight) := by
  rintro ⟨haxis, hw⟩
  obtain ⟨C, hC⟩ := log_deriv_bound haxis hw completed_growth
  obtain ⟨R, hR, h⟩ := log_deriv_unbounded C
  exact h.not_ge (hC R hR)

example : ∃ R : ℝ, 1 ≤ R ∧ 0 < (logDeriv completed R).re := log_deriv_unbounded 0

example : {t : ℝ | |t| ≤ 1 ∧ completed (t * Complex.I) = 0}.Finite :=
  finite_ordinates 1 zero_le_one

example : mass 1 0 = 0 := by simp [mass, mult_zero]

example : NonnegativeForms (fun _ => 0) := by
  intro S q
  simp

example : weight 0 = 1 := weight_zero
example : weight 1 = mult 1 / rho 1 := by simp [weight]

-- Each class leads again beyond the tie at five.
example : ∃ n : ℕ, 5 < n ∧ 0 < excess n := by
  by_contra! h
  apply no_eventual_sign (a := -1) (by norm_num)
  filter_upwards [Filter.eventually_gt_atTop 5] with n hn
  rw [abs_of_nonpos (h n hn), neg_one_mul]

example : ∃ n : ℕ, 5 < n ∧ excess n < 0 := by
  by_contra! h
  apply no_eventual_sign (a := 1) (by norm_num)
  filter_upwards [Filter.eventually_gt_atTop 5] with n hn
  rw [abs_of_nonneg (h n hn), one_mul]

open MathlibExt.NumberTheory.ChebyshevSignChangeWanted.NumberTheory.ChebyshevSignChangeProblem

example : 3 ∈ chebyshevLead := by
  change Nat.primeCountingMod 3 4 1 < Nat.primeCountingMod 3 4 3
  decide

example : 5 ∉ chebyshevLead := by
  change ¬ Nat.primeCountingMod 5 4 1 < Nat.primeCountingMod 5 4 3
  decide

example : {n : ℕ | Nat.primeCountingMod n 4 1 < Nat.primeCountingMod n 4 3}.Infinite ∧
    {n : ℕ | Nat.primeCountingMod n 4 3 < Nat.primeCountingMod n 4 1}.Infinite :=
  chebyshev_sign_change
