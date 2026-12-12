/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Scaling multiamicable tuples

Multiplicativity of the divisor sum for coprime arguments reduces the scaling
criterion to clearing the two denominators in the given rational equality.
-/

namespace MathlibExt.NumberTheory.AmicableWanted

/-- **Theorem 4**: if `a`, all `N_i` and all `α_i` are
positive, `gcd(a, N_i) = 1` for all `i` and
`σ(a)/a = (α₁N₁ + ⋯ + α_kN_k)/σ(N_i)` for every `i`, then
`aN₁, …, aN_k` satisfy the multiamicable equations
`σ(aN_j) = α₁aN₁ + ⋯ + α_kaN_k` for every `j` (the paper's
convention `n₁ < ⋯ < n_k` is not part of the conclusion).

Source: Stoyan Dimitrov, "Generalizations of Amicable
Numbers", Journal of Integer Sequences 28 (2025), Article
25.4.2, Theorem 4. -/
public theorem sigma_mul_eq_sum_of_sigma_div_eq (k a : ℕ) (N α : Fin k → ℕ)
    (ha : 0 < a) (hN : ∀ i, 0 < N i) (hα : ∀ i, 0 < α i)
    (hcop : ∀ i, Nat.Coprime a (N i))
    (heq : ∀ i, (ArithmeticFunction.sigma 1 a : ℚ) / a =
      (∑ j, α j * N j : ℕ) / (ArithmeticFunction.sigma 1 (N i) : ℚ)) :
    ∀ i, ArithmeticFunction.sigma 1 (a * N i) = ∑ j, α j * (a * N j) := by
  -- The positivity of the weights is part of the statement, not of the cancellation.
  have _ := hα
  intro i
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hσ : 0 < ArithmeticFunction.sigma 1 (N i) :=
    ArithmeticFunction.sigma_pos 1 (N i) (hN i).ne'
  have hσ' : (ArithmeticFunction.sigma 1 (N i) : ℚ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hmul : ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 (N i) =
      (∑ j, α j * N j) * a := by
    exact_mod_cast (div_eq_div_iff ha' hσ').mp (heq i)
  calc
    _ = ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 (N i) :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop i)
    _ = (∑ j, α j * N j) * a := hmul
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by ac_rfl)

end MathlibExt.NumberTheory.AmicableWanted
