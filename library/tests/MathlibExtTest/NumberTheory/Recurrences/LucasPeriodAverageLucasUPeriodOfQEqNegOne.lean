/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodOfQEqNegOne
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Tests for Lucas periods with `Q = -1`

The Fibonacci sequence exercises all three odd-prime-power classifications,
including a square prime power, and the odd period modulo two. The Pell sequence
exercises the even period modulo two when the first parameter is even.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 3.1.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodOfQEqNegOne

open MetaMathlibExt

private theorem neg_one_nondegenerate (P : ℤ) (hP : P ≠ 0) :
    IsNondegenerateLucasPair P (-1) := by
  refine ⟨by norm_num, ?_⟩
  intro α β hsum hprod hfin
  have hβ : β ≠ 0 := by
    intro h
    simp only [h, mul_zero] at hprod
    norm_num at hprod
  have hn : ‖α‖ = ‖β‖ := by
    have h := hfin.norm_eq_one
    rw [norm_div] at h
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ)).mp h
  have hsq := congrArg (fun r : ℝ => r ^ 2) hn
  simp only [Complex.sq_norm, Complex.normSq_apply] at hsq
  have hr := congrArg Complex.re hsum
  have hi := congrArg Complex.im hsum
  have hp := congrArg Complex.re hprod
  norm_num only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.intCast_re, Complex.intCast_im] at hr hi hp
  have hbi : β.im = -α.im := by linarith
  rw [hbi] at hsq hp
  have hmul : (α.re - β.re) * (P : ℝ) = 0 := by
    rw [← hr]
    nlinarith [hsq]
  have hPReal : (P : ℝ) ≠ 0 := by exact_mod_cast hP
  have hab : α.re = β.re := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hPReal)
  rw [hab] at hp
  nlinarith [sq_nonneg β.re, sq_nonneg α.im]

private theorem fibonacci_restricted (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hz : (m : ℤ) ∣ lucasU fibonacciLucasParams r)
    (hc : IsCoprime (lucasU fibonacciLucasParams (r + 1)) (m : ℤ))
    (hn : ∀ n : ℕ, 0 < n → n < r → ¬ (m : ℤ) ∣ lucasU fibonacciLucasParams n) :
    lucasURestrictedPeriod fibonacciLucasParams m = r := by
  obtain ⟨-, hρpos, -, hshift⟩ := lucasUPeriod_isPeriod_of_secondOrder
    fibonacciLucasParams m hm (by exact ⟨0, -1, by norm_num [fibonacciLucasParams]⟩)
    _ (lucasU_add_two fibonacciLucasParams)
  have hρzero : (m : ℤ) ∣ lucasU fibonacciLucasParams
      (lucasURestrictedPeriod fibonacciLucasParams m) := by
    simpa only [Nat.zero_add, lucasU_zero, mul_zero, Int.modEq_zero_iff_dvd] using hshift 0
  have hρle := lucasURestrictedPeriod_le_of_return fibonacciLucasParams m r hr hz hc
  by_contra h
  exact hn _ hρpos (by omega) hρzero

private theorem fibonacci_rho_eleven : lucasURestrictedPeriod fibonacciLucasParams 11 = 10 := by
  apply fibonacci_restricted 11 10 (by decide) (by decide)
  · norm_num [lucasU, fibonacciLucasParams]
  · norm_num [lucasU, fibonacciLucasParams, Int.isCoprime_iff_gcd_eq_one]
  · intro n hn hlt
    interval_cases n <;> norm_num [lucasU, fibonacciLucasParams]

private theorem fibonacci_rho_three : lucasURestrictedPeriod fibonacciLucasParams 3 = 4 := by
  apply fibonacci_restricted 3 4 (by decide) (by decide)
  · norm_num [lucasU, fibonacciLucasParams]
  · norm_num [lucasU, fibonacciLucasParams, Int.isCoprime_iff_gcd_eq_one]
  · intro n hn hlt
    interval_cases n <;> norm_num [lucasU, fibonacciLucasParams]

private theorem fibonacci_rho_five : lucasURestrictedPeriod fibonacciLucasParams 5 = 5 := by
  apply fibonacci_restricted 5 5 (by decide) (by decide)
  · norm_num [lucasU, fibonacciLucasParams]
  · norm_num [lucasU, fibonacciLucasParams, Int.isCoprime_iff_gcd_eq_one]
  · intro n hn hlt
    interval_cases n <;> norm_num [lucasU, fibonacciLucasParams]

private theorem fibonacci_rho_nine : lucasURestrictedPeriod fibonacciLucasParams 9 = 12 := by
  apply fibonacci_restricted 9 12 (by decide) (by decide)
  · norm_num [lucasU, fibonacciLucasParams]
  · norm_num [lucasU, fibonacciLucasParams, Int.isCoprime_iff_gcd_eq_one]
  · intro n hn hlt
    interval_cases n <;> norm_num [lucasU, fibonacciLucasParams]

private theorem fibonacci_rho_two : lucasURestrictedPeriod fibonacciLucasParams 2 = 3 := by
  apply fibonacci_restricted 2 3 (by decide) (by decide)
  · norm_num [lucasU, fibonacciLucasParams]
  · norm_num [lucasU, fibonacciLucasParams, Int.isCoprime_iff_gcd_eq_one]
  · intro n hn hlt
    interval_cases n <;> norm_num [lucasU, fibonacciLucasParams]

example : lucasUPeriod fibonacciLucasParams 11 = 10 := by
  have h := (lucasUPeriod_of_q_eq_neg_one fibonacciLucasParams rfl
    (neg_one_nondegenerate 1 (by decide)) 11 (by decide)).2.1
    11 1 (by decide) (by decide) (by decide) (by decide)
  simpa only [fibonacci_rho_eleven] using h.1 (by simp [fibonacci_rho_eleven])

example : lucasUPeriod fibonacciLucasParams 3 = 8 := by
  have h := (lucasUPeriod_of_q_eq_neg_one fibonacciLucasParams rfl
    (neg_one_nondegenerate 1 (by decide)) 3 (by decide)).2.1
    3 1 (by decide) (by decide) (by decide) (by decide)
  simpa only [fibonacci_rho_three] using h.2.1 (by simp [fibonacci_rho_three])

example : lucasUPeriod fibonacciLucasParams 5 = 20 := by
  have h := (lucasUPeriod_of_q_eq_neg_one fibonacciLucasParams rfl
    (neg_one_nondegenerate 1 (by decide)) 5 (by decide)).2.1
    5 1 (by decide) (by decide) (by decide) (by decide)
  simpa only [fibonacci_rho_five] using h.2.2 (by simp [fibonacci_rho_five])

example : lucasUPeriod fibonacciLucasParams 9 = 24 := by
  have h := (lucasUPeriod_of_q_eq_neg_one fibonacciLucasParams rfl
    (neg_one_nondegenerate 1 (by decide)) 9 (by decide)).2.1
    3 2 (by decide) (by decide) (by decide) (by decide)
  simpa only [fibonacci_rho_nine] using h.2.1 (by simp [fibonacci_rho_nine])

example : lucasUPeriod fibonacciLucasParams 2 = 3 ∧
    Odd (lucasUPeriod fibonacciLucasParams 2) ∧
    ¬ Even (lucasUPeriod fibonacciLucasParams 2) := by
  have h := (lucasUPeriod_of_q_eq_neg_one fibonacciLucasParams rfl
    (neg_one_nondegenerate 1 (by decide)) 2 (by decide)).1
  have hd : lucasUPeriod fibonacciLucasParams 2 ∣ 3 := by
    apply (lucasUPeriod_dvd_iff fibonacciLucasParams 2 3).mpr
    norm_num [lucasU, fibonacciLucasParams]
  obtain ⟨hp, -, -, -⟩ := lucasUPeriod_isPeriod_of_secondOrder fibonacciLucasParams 2
    (by decide) (by exact ⟨0, -1, by norm_num [fibonacciLucasParams]⟩)
    _ (lucasU_add_two fibonacciLucasParams)
  have hb := Nat.le_of_dvd (by decide : 0 < 3) hd
  rw [fibonacci_rho_two] at h
  have heq : lucasUPeriod fibonacciLucasParams 2 = 3 := by omega
  exact ⟨heq, by rw [heq]; decide, by rw [heq]; decide⟩

private def pell : LucasSequenceParams := ⟨2, -1, by decide⟩

example : lucasUPeriod pell 2 = 2 ∧ Even (lucasUPeriod pell 2) := by
  have h := (lucasUPeriod_of_q_eq_neg_one pell rfl
    (neg_one_nondegenerate 2 (by decide)) 2 (by decide)).2.2
    (by norm_num [pell])
  have hd : lucasUPeriod pell 2 ∣ 2 := by
    apply (lucasUPeriod_dvd_iff pell 2 2).mpr
    norm_num [lucasU, pell]
  obtain ⟨hp, -, -, -⟩ := lucasUPeriod_isPeriod_of_secondOrder pell 2
    (by decide) (by exact ⟨0, -1, by norm_num [pell]⟩) _ (lucasU_add_two pell)
  have hb := Nat.le_of_dvd (by decide : 0 < 2) hd
  have heq : lucasUPeriod pell 2 = 2 := by
    have hmod := Nat.even_iff.mp h
    omega
  exact ⟨heq, h⟩

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodOfQEqNegOne
