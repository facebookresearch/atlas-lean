/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.NumberTheory.TribonacciSequenceWithInitialValues001
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tribonacci differences change sign within three steps

Let $T_n$ be the Tribonacci numbers and let $\alpha$ be a real number with
$\alpha^3 = \alpha^2 + \alpha + 1$. For every $n$, the three numbers $T_{k+1} - \alpha T_k$ with
$k = n, n + 1, n + 2$ are neither all positive nor all negative
(`tribonacci_succ_sub_mul_sign_changes`).
-/

namespace MetaMathlibExt

/-- **Tribonacci differences do not keep one strict sign for three steps.** Let $T_n$ be the
Tribonacci numbers ($T_0 = T_1 = 0$, $T_2 = 1$, $T_{n+3} = T_{n+2} + T_{n+1} + T_n$) and let
$\alpha$ be a real number with $\alpha^3 = \alpha^2 + \alpha + 1$. Then for every $n \ge 0$ the
three numbers $T_{k+1} - \alpha T_k$ for $k = n, n + 1, n + 2$ are neither all positive nor all
negative.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 3 (`jis-2025-25.5.4-prop-3`). -/
public theorem tribonacci_succ_sub_mul_sign_changes (α : ℝ)
    (hα : α ^ 3 = α ^ 2 + α + 1) (n : ℕ) :
    ¬ (∀ i < 3, 0 < (tribonacci (n + i + 1) : ℝ) - α * tribonacci (n + i)) ∧
      ¬ (∀ i < 3, (tribonacci (n + i + 1) : ℝ) - α * tribonacci (n + i) < 0) := by
  -- The only real root of `X ^ 3 - X ^ 2 - X - 1` exceeds `1`.
  have hα1 : 1 < α := by nlinarith [sq_nonneg α, sq_nonneg (α - 1), sq_nonneg (α + 1)]
  -- Writing `e k = T (k + 1) - α * T k`, the recurrence and the equation for `α` give
  -- `α * e (n + 2) + α * (α - 1) * e (n + 1) + e n = 0`, whose coefficients are positive.
  have key : α * ((tribonacci (n + 3) : ℝ) - α * tribonacci (n + 2)) +
      α * (α - 1) * ((tribonacci (n + 2) : ℝ) - α * tribonacci (n + 1)) +
      ((tribonacci (n + 1) : ℝ) - α * tribonacci n) = 0 := by
    have h3 : (tribonacci (n + 3) : ℝ) =
        tribonacci n + tribonacci (n + 1) + tribonacci (n + 2) := by
      exact_mod_cast tribonacci_add_three n
    rw [h3]
    linear_combination (-(tribonacci (n + 1) : ℝ)) * hα
  have ha : 0 < α := by linarith
  have hb : 0 < α * (α - 1) := mul_pos ha (by linarith)
  constructor
  · intro h
    have h0 : 0 < (tribonacci (n + 1) : ℝ) - α * tribonacci n := by simpa using h 0 (by norm_num)
    have h1 : 0 < (tribonacci (n + 2) : ℝ) - α * tribonacci (n + 1) := by
      simpa [add_assoc] using h 1 (by norm_num)
    have h2 : 0 < (tribonacci (n + 3) : ℝ) - α * tribonacci (n + 2) := by
      simpa [add_assoc] using h 2 (by norm_num)
    nlinarith [mul_pos ha h2, mul_pos hb h1]
  · intro h
    have h0 : (tribonacci (n + 1) : ℝ) - α * tribonacci n < 0 := by simpa using h 0 (by norm_num)
    have h1 : (tribonacci (n + 2) : ℝ) - α * tribonacci (n + 1) < 0 := by
      simpa [add_assoc] using h 1 (by norm_num)
    have h2 : (tribonacci (n + 3) : ℝ) - α * tribonacci (n + 2) < 0 := by
      simpa [add_assoc] using h 2 (by norm_num)
    nlinarith [mul_neg_of_pos_of_neg ha h2, mul_neg_of_pos_of_neg hb h1]

end MetaMathlibExt
