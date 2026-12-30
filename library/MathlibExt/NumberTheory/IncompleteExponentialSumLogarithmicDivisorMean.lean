/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.IncompleteExponentialSumLogarithmicDivisorMean.Hyperbola
public import MathlibExt.NumberTheory.IncompleteExponentialSumLogarithmicDivisorMean.Blocks
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The logarithmic mean of the divisor function

The hyperbola method identifies the constant and reduces the error to centered fractional
parts. Dyadic reciprocal sums give the required estimate from the first square onward.
-/

namespace MetaMathlibExt

open Finset Real LogarithmicDivisorMean

local notation "γ" => Real.eulerMascheroniConstant

private lemma small_divisor_mean {C x : ℝ} (hC : C ∈ Set.Icc 0.33 0.74) (hx : 2 ≤ x)
    (hu : x < 4) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) / n) -
      (log x ^ 2 / 2 + 2 * γ * log x + C)| ≤ 2.1 * log x / x ^ ((2 : ℝ) / 3) := by
  have xp : 0 < x := by linarith
  have hp : 0 < x ^ ((2 : ℝ) / 3) := by positivity
  have hpow : (x ^ ((2 : ℝ) / 3)) ^ 3 = x ^ 2 := by
    rw [← rpow_mul_natCast xp.le, show (2 : ℝ) / 3 * ↑(3 : ℕ) = ↑(2 : ℕ) by norm_num,
      rpow_natCast]
  obtain ⟨hl, hh⟩ := hC
  obtain ⟨hgl, hgu⟩ := eulerMascheroniConstant_mem_Ioo_decimal
  by_cases h : x < 3
  · have hs : (∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) / n) = 2 := by
      rw [(Nat.floor_eq_iff xp.le).mpr (show ((2 : ℕ) : ℝ) ≤ x ∧ x < ↑(2 : ℕ) + 1 by
        norm_num; exact ⟨hx, h⟩)]
      norm_num [show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Nat.prime_two.divisors]
    have hb : x ^ ((2 : ℝ) / 3) ≤ 2.1 := by
      by_contra! h'
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.1) h'.le 3
      nlinarith
    have h₁ : 0.693 ≤ log x := by linarith [log_le_log (by norm_num) hx, log_two_gt_d9]
    have h₂ : log x ≤ 1.099 := by linarith [log_le_log xp h.le, log_three_lt_d9]
    rw [hs]
    refine le_trans (b := 0.65) ?_ ((le_div_iff₀ hp).mpr (by linarith))
    apply abs_le.mpr
    constructor <;> nlinarith
  · have hs : (∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) / n) = 8 / 3 := by
      rw [(Nat.floor_eq_iff xp.le).mpr (show ((3 : ℕ) : ℝ) ≤ x ∧ x < ↑(3 : ℕ) + 1 by
        norm_num; exact ⟨le_of_not_gt h, hu⟩)]
      norm_num [show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, Nat.prime_two.divisors,
        Nat.prime_three.divisors]
    have hb : x ^ ((2 : ℝ) / 3) ≤ 2.6 := by
      by_contra! h'
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.6) h'.le 3
      nlinarith
    have h₁ : 1.098 ≤ log x := by
      linarith [log_le_log (by norm_num) (le_of_not_gt h), log_three_gt_d9]
    have h₂ : log x ≤ 1.387 := by linarith [log_le_log xp hu.le, log_four_eq, log_two_lt_d9]
    rw [hs]
    refine le_trans (b := 0.7) ?_ ((le_div_iff₀ hp).mpr (by linarith))
    apply abs_le.mpr
    constructor <;> nlinarith

/-- **Explicit asymptotic for the logarithmic mean of the divisor function.** Let $\tau(n)$ be
the number of positive divisors of $n$ and let $\gamma$ be the Euler–Mascheroni constant. There
is a real constant $C$ such that $\sum_{k=1}^{N} \frac{\log k}{k} - \frac{(\log N)^2}{2}$ tends
to $\frac{\gamma^2 - C}{2}$ as $N \to \infty$ and such that for every real $x \ge 2$,
$\left|\sum_{1 \le n \le x} \frac{\tau(n)}{n} -
\left(\frac{(\log x)^2}{2} + 2\gamma \log x + C\right)\right| \le \frac{2.1 \log x}{x^{2/3}}$.

The first condition says that $C = \gamma^2 - 2\gamma_1$, where
$\gamma_1 = \lim_{N \to \infty} \left(\sum_{k=1}^{N} \frac{\log k}{k} - \frac{(\log N)^2}{2}\right)$
is the first Stieltjes constant.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Lemma 7.1 (`integers-2025-A48-lem-7-1`). -/
public theorem exists_sum_card_divisors_div_sub_le :
    ∃ C : ℝ,
      Filter.Tendsto
          (fun N : ℕ => ∑ k ∈ Icc 1 N, Real.log k / k - Real.log N ^ 2 / 2)
          Filter.atTop (nhds ((Real.eulerMascheroniConstant ^ 2 - C) / 2)) ∧
        ∀ x : ℝ, 2 ≤ x →
          |∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) / n -
              (Real.log x ^ 2 / 2 + 2 * Real.eulerMascheroniConstant * Real.log x + C)| ≤
            2.1 * Real.log x / x ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hlim, hC, hsum⟩ := exists_divisor_mean_error
  refine ⟨C, hlim, fun x hx => ?_⟩
  rcases lt_or_ge x 4 with h | h
  · exact small_divisor_mean hC hx h
  have xp : 0 < x := by linarith
  have he : exp (log x / 3) * x ^ ((2 : ℝ) / 3) = x := by
    rw [rpow_def_of_pos xp, ← exp_add, show log x / 3 + log x * (2 / 3) = log x by ring,
      exp_log xp]
  apply (mul_le_mul_iff_right₀ xp).mp
  refine ((hsum x h).trans (sawtooth_budget h)).trans (le_of_eq ?_)
  rw [← mul_div_assoc, eq_div_iff (by positivity), mul_assoc (2.1 * log x), he, mul_comm]

end MetaMathlibExt
