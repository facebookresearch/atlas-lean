/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareSplittingConvolutionSumAsymptoticOfLSeriesEqZetaSqDivZetaTwoMul
import MathlibExt.NumberTheory.LSeries.PowerFree
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Tests for partial-sum asymptotics of the zeta quotient

The identity Dirichlet series gives the nonzero leading coefficient `1 / riemannZeta 2`.
A second instance doubles every coefficient and both main terms.
-/

open Filter Asymptotics

namespace MetaMathlibExt.AsymptoticTests

private noncomputable def quotientCoefficients : ℕ → ℂ :=
  LSeries.convolution (fun n => (|ArithmeticFunction.moebius n| : ℤ)) 1

private lemma quotientCoefficients_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum quotientCoefficients s (riemannZeta s ^ 2 / riemannZeta (2 * s)) := by
  have h := (Nat.LSeriesHasSum_abs_moebius hs).convolution (LSeriesHasSum_one hs)
  convert h using 1
  · rfl
  · ring

private lemma lseries_double (a : ℕ → ℂ) (s : ℂ) :
    LSeries (fun n => 2 * a n) s = 2 * LSeries a s := by
  simpa only [Pi.smul_def, smul_eq_mul] using LSeries_smul a 2 s

private lemma summable_double (a : ℕ → ℂ) (s : ℂ) (ha : LSeriesSummable a s) :
    LSeriesSummable (fun n => 2 * a n) s := by
  simpa only [Pi.smul_def, smul_eq_mul] using ha.smul 2

private lemma delta_summable (s : ℂ) : LSeriesSummable LSeries.delta s := by
  change Summable (fun n => LSeries.term LSeries.delta s n)
  simp_rw [LSeries.term_delta]
  exact (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).summable

example :
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, quotientCoefficients n -
      (1 / riemannZeta 2 * x * Real.log x +
        1 / riemannZeta 2 * (2 * Real.eulerMascheroniConstant - 1 -
          2 * deriv riemannZeta 2 / riemannZeta 2) * x))
      =O[atTop] fun x => x ^ (1 / 2 : ℝ) * Real.log x ^ 3 := by
  have h := sum_asymptotic_of_LSeries_eq_zeta_sq_div_zeta_two_mul
    quotientCoefficients LSeries.delta (σ₀ := 0) (by norm_num)
    (fun s _ => delta_summable s)
    (fun s hs => ⟨(quotientCoefficients_hasSum hs).LSeriesSummable, by
      simp only [(quotientCoefficients_hasSum hs).LSeries_eq, LSeries_delta, Pi.one_apply,
        mul_one]⟩)
    (by simp [LSeries_delta])
  simpa only [LSeries_delta, Pi.one_apply, deriv_one, Pi.zero_apply, zero_div, add_zero] using h

example :
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 2 * quotientCoefficients n -
      (2 / riemannZeta 2 * x * Real.log x +
        2 / riemannZeta 2 * (2 * Real.eulerMascheroniConstant - 1 -
          2 * deriv riemannZeta 2 / riemannZeta 2) * x))
      =O[atTop] fun x => x ^ (1 / 2 : ℝ) * Real.log x ^ 3 := by
  have hg (s : ℂ) : LSeriesSummable (fun n => 2 * LSeries.delta n) s :=
    summable_double LSeries.delta s (delta_summable s)
  have hG : LSeries (fun n => 2 * LSeries.delta n) = fun _ => 2 := by
    funext s
    rw [lseries_double, LSeries_delta]
    simp
  have h := sum_asymptotic_of_LSeries_eq_zeta_sq_div_zeta_two_mul
    (fun n => 2 * quotientCoefficients n) (fun n => 2 * LSeries.delta n)
    (σ₀ := 0) (by norm_num) (fun s _ => hg s)
    (fun s hs => ⟨summable_double quotientCoefficients s
      (quotientCoefficients_hasSum hs).LSeriesSummable, by
      rw [lseries_double, (quotientCoefficients_hasSum hs).LSeries_eq, hG]
      ring⟩)
    (by rw [hG]; norm_num)
  simpa only [hG, deriv_const, zero_div, add_zero] using h

end MetaMathlibExt.AsymptoticTests
