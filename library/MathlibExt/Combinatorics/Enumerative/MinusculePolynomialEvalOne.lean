/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomial
import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialClosedForm
import Mathlib.Tactic.LinearCombination

/-!
# The minuscule polynomials at one

## Implementation notes

The proof evaluates the binomial closed form `minusculePolynomialA_comp_sq`,
$16x\, N_n(x^2) = 2(n+1)x \bigl((1+x)^{2n} + (1-x)^{2n}\bigr) -
\bigl((1+x)^{2n+2} - (1-x)^{2n+2}\bigr)$, at $x = 1$. For $n \ge 1$ the powers of $1 - x$ vanish
there, which leaves $16\, N_n(1) = 2(n+1)\, 4^n - 4^{n+1} = 2(n-1)\, 4^n$.
-/

namespace MetaMathlibExt

open Polynomial

/-- **Bourn–Erickson formula for the minuscule polynomials at one.** For every integer $n \ge 1$,
the type-A minuscule polynomial $N_n$ satisfies $N_n(1) = (n - 1)\, 2^{2n-3}$.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Corollary 11. -/
public theorem minusculePolynomialA_eval_one (n : ℕ) (hn : 1 ≤ n) :
    (minusculePolynomialA n).eval 1 = ((n : ℚ) - 1) * 2 ^ ((2 * n : ℤ) - 3) := by
  have h := congrArg (eval 1) (minusculePolynomialA_comp_sq n)
  simp only [eval_mul, eval_C, eval_X, eval_comp, eval_pow, eval_add, eval_sub, eval_one,
    one_pow, mul_one, sub_self] at h
  rw [zero_pow (by omega), zero_pow (by omega), pow_succ, pow_succ] at h
  rw [zpow_sub₀ two_ne_zero, show (2 * n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  norm_num at h ⊢
  linear_combination h / 16

end MetaMathlibExt
