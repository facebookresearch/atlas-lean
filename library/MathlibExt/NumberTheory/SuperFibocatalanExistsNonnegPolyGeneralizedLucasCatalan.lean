/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasProductQuotient

import Mathlib.Tactic.LinearCombination

/-!
# Nonnegative coefficients of generalized Lucas Catalan numbers

* `MathlibExt.NumberTheory.SuperFibocatalanWanted.exists_nonneg_poly_generalizedLucasCatalan`
  proves the generalized Lucas Catalan quotient has nonnegative integer coefficients.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.SuperFibocatalanWanted

open MetaMathlibExt

section Helpers

private lemma generalizedLucasCatalan_floor_le (r n d : ℕ) (hd : 0 < d) :
    r / d + n / d + (n + r + 1) / d ≤ (2 * r + 1) / d + (2 * n) / d := by
  have hr := (Nat.mod_add_div r d).symm
  have hn := (Nat.mod_add_div n d).symm
  have hsum : n + r + 1 = (n % d + r % d + 1) + d * (n / d + r / d) := by
    linear_combination hr + hn
  have hdoubleR : 2 * r + 1 = (2 * (r % d) + 1) + d * (2 * (r / d)) := by
    linear_combination 2 * hr
  have hdoubleN : 2 * n = 2 * (n % d) + d * (2 * (n / d)) := by
    linear_combination 2 * hn
  rw [hsum, hdoubleR, hdoubleN, Nat.add_mul_div_left _ _ hd,
    Nat.add_mul_div_left _ _ hd, Nat.add_mul_div_left _ _ hd]
  suffices hrem : (n % d + r % d + 1) / d ≤ (2 * (r % d) + 1) / d + (2 * (n % d)) / d by
    omega
  -- The sum of the remainders plus one is bounded by one of the doubled remainders.
  by_cases h : n % d ≤ r % d
  · have hle : n % d + r % d + 1 ≤ 2 * (r % d) + 1 := by omega
    exact (Nat.div_le_div_right hle).trans (Nat.le_add_right ..)
  · have hle : n % d + r % d + 1 ≤ 2 * (n % d) := by omega
    exact (Nat.div_le_div_right hle).trans (Nat.le_add_left ..)

end Helpers

/-- **Lucas generalized FiboCatalan numbers have non-negative coefficients.** Let $\{k\}$ be
the Lucas polynomials in $s$ and $t$ ($\{0\} = 0$, $\{1\} = 1$, $\{k+2\} = s\{k+1\} + t\{k\}$)
and let $\{k\}! = \{1\}\{2\} \cdots \{k\}$ be the Lucas factorial. For all natural numbers
$r$ and $n$ there is a polynomial $p \in \mathbb{Z}[s, t]$ with non-negative coefficients such
that $p \, \{r\}! \, \{n\}! \, \{n+r+1\}! = \{2r+1\}! \, \{2n\}!$; that is, with
$J_{\{r\}} = \{2r+1\}!/\{r\}!$, the Lucas analogue $J_{\{r\}} \, \{2n\}!/(\{n\}! \, \{n+r+1\}!)$
of the generalized FiboCatalan number is a polynomial in $s$ and $t$ with non-negative integer
coefficients.

Source: Kendra Killpatrick, "Super FiboCatalan Numbers and
Their Lucas Analogues", Theorem 4. -/
public theorem exists_nonneg_poly_generalizedLucasCatalan
    (r n : ℕ) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      (∀ σ : Fin 2 →₀ ℕ, 0 ≤ p.coeff σ) ∧
      p * (lucasFactorial r * lucasFactorial n *
          lucasFactorial (n + r + 1)) =
        lucasFactorial (2 * r + 1) * lucasFactorial (2 * n)
    := by
  simpa only [one_mul, lucasFactorial] using
    exists_lucasFactorialQuotient_of_floor 1 r n (n + r + 1) (2 * r + 1) (2 * n)
      Nat.one_pos (generalizedLucasCatalan_floor_le r n)

end MathlibExt.NumberTheory.SuperFibocatalanWanted
