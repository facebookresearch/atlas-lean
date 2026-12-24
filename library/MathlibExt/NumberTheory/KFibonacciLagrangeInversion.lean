/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Binomial
public import MathlibExt.NumberTheory.FibonacciBinomialSum
public import MathlibExt.NumberTheory.KFibonacciAlternatingBinomial
public import MathlibExt.NumberTheory.KFibonacciBinomialTruncation
public import MathlibExt.NumberTheory.KFibonacciTruncatedRecurrence
public import MathlibExt.NumberTheory.GoldenRatioBinomialSeries
public import MathlibExt.NumberTheory.KFibonacciLagrangeInversionLagrangeInversionFormulaAnalytic
public import MathlibExt.NumberTheory.KFibonacciLagrangeInversionHasSumChooseDivTwoPowKFibonacciRoot
public import MathlibExt.NumberTheory.KFibonacciLagrangeInversionKFibonacciRootPowEqBinomialSeries

import Mathlib.Tactic.Ring

/-!
# Difference binomial series at the k-Fibonacci root

`hasSum_binomial_series_kFibonacci_asymptotic` sums the difference of two binomial
coefficients by Pascal's identity and the binomial series at the positive characteristic root.
-/

namespace MetaMathlibExt

section Helpers

private lemma choose_difference (x : ℤ) (ℓ : ℕ) :
    Ring.choose x ℓ - (if ℓ = 0 then 0 else Ring.choose x (ℓ - 1)) =
      2 * Ring.choose x ℓ - Ring.choose (x + 1) ℓ := by
  cases ℓ with
  | zero => simp
  | succ ℓ =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    rw [Ring.choose_succ_succ]
    ring

private lemma scaled_sum (n : ℕ) (α D : ℝ) (hα : α ≠ 0) :
    (2 : ℝ) ^ ((n : ℤ) - 2) *
        (2 * (2 ^ (-(n : ℤ) + 1) * α ^ (n : ℤ) / D) -
          2 ^ ((1 - (n : ℤ)) + 1) * α ^ (-(1 - (n : ℤ))) / D) =
      (α - 1) / D * α ^ ((n : ℤ) - 1) := by
  have h₁ : (2 : ℝ) ^ ((n : ℤ) - 2) * 2 * 2 ^ (-(n : ℤ) + 1) = 1 := by
    calc
      _ = (2 : ℝ) ^ (((n : ℤ) - 2) + 1 + (-(n : ℤ) + 1)) := by
        simp only [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      _ = 1 := by rw [show ((n : ℤ) - 2) + 1 + (-(n : ℤ) + 1) = 0 by ring, zpow_zero]
  have h₂ : (2 : ℝ) ^ ((n : ℤ) - 2) * 2 ^ ((1 - (n : ℤ)) + 1) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show ((n : ℤ) - 2) + ((1 - (n : ℤ)) + 1) = 0 by ring, zpow_zero]
  have h₃ : -(1 - (n : ℤ)) = (n : ℤ) - 1 := by ring
  have h₄ : α ^ (n : ℤ) = α ^ ((n : ℤ) - 1) * α := by
    calc
      _ = α ^ (((n : ℤ) - 1) + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [zpow_add₀ hα, zpow_one]
  calc
    _ = ((2 : ℝ) ^ ((n : ℤ) - 2) * 2 * 2 ^ (-(n : ℤ) + 1)) * α ^ (n : ℤ) / D -
        ((2 : ℝ) ^ ((n : ℤ) - 2) * 2 ^ ((1 - (n : ℤ)) + 1)) *
          α ^ (-(1 - (n : ℤ))) / D := by ring
    _ = _ := by rw [h₁, h₂, h₃, h₄]; ring

end Helpers

@[expose] public section

/-- **Difference binomial series at the $k$-Fibonacci root.** Let $k \ge 2$ be a natural number
and $\rho > 0$ a real number with $\rho^k = 1 + \rho + \cdots + \rho^{k-1}$, and for an integer
$x$ and a natural number $j$ let $\binom{x}{j} = x(x-1)\cdots(x-j+1)/j!$. For every natural number
$n \ne 1$ the series below converges absolutely and
$$
2^{n-2} \sum_{\ell \ge 0} \left(\binom{(k+1)\ell - n}{\ell} - \binom{(k+1)\ell - n}{\ell - 1}\right)
2^{-(k+1)\ell} = \frac{\rho - 1}{(k+1)\rho - 2k} \rho^{n-1},
$$
where the term $\binom{(k+1)\ell - n}{\ell - 1}$ is taken to be $0$ for $\ell = 0$.

Source: Bakir Farhi, *Some Applications of the Lagrange Inversion Formula for the
k-Fibonacci Numbers*, Journal of Integer Sequences 27 (2024), Article 24.1.1, Theorem 8
(`jis-2024-24.1.1-thm-8`), with `As_n^{(k)}` from equation (8). -/
public theorem hasSum_binomial_series_kFibonacci_asymptotic (k n : ℕ) (hk : 2 ≤ k)
    (hn : n ≠ 1) (α : ℝ) (hα : 0 < α) (hroot : α ^ k = ∑ i ∈ Finset.range k, α ^ i) :
    HasSum (fun ℓ : ℕ => (2 : ℝ) ^ ((n : ℤ) - 2) *
        ((Ring.choose (((k + 1) * ℓ : ℕ) - (n : ℤ)) ℓ -
          (if ℓ = 0 then 0 else Ring.choose (((k + 1) * ℓ : ℕ) - (n : ℤ)) (ℓ - 1)) : ℤ) : ℝ) /
        2 ^ ((k + 1) * ℓ))
      ((α - 1) / ((k + 1) * α - 2 * k) * α ^ ((n : ℤ) - 1))
    := by
  by_cases he : n = 1
  · exact (hn he).elim
  have h₁ := hasSum_choose_div_two_pow_kFibonacci_root k hk (-(n : ℤ)) α hα hroot
  have h₂ := hasSum_choose_div_two_pow_kFibonacci_root k hk (1 - (n : ℤ)) α hα hroot
  have hs := ((h₁.mul_left 2).sub h₂).mul_left ((2 : ℝ) ^ ((n : ℤ) - 2))
  simp only [neg_neg] at hs
  rw [scaled_sum n α _ hα.ne'] at hs
  refine hs.congr_fun fun ℓ => ?_
  rw [show (((k + 1) * ℓ : ℕ) : ℤ) + -(n : ℤ) =
      (((k + 1) * ℓ : ℕ) : ℤ) - (n : ℤ) by ring,
    show (((k + 1) * ℓ : ℕ) : ℤ) + (1 - (n : ℤ)) =
      (((k + 1) * ℓ : ℕ) : ℤ) - (n : ℤ) + 1 by ring,
    choose_difference]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  ring

end

end MetaMathlibExt
