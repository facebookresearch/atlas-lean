/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiTwoSquareCount
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Count signed two-square representations of a square

## References

* Eric W. Weisstein, [*Pythagorean Triple*](https://mathworld.wolfram.com/PythagoreanTriple.html), MathWorld, equations (30)–(32).
-/

namespace SumSquares

/-- **Two-square representations of a square.** For $n>0$, the signed ordered representations
of $n^2$ are counted by $4\prod_{p\mid n,\,p\equiv1\bmod4}(2v_p(n)+1)$, where each distinct
prime contributes one factor.

Source: E. W. Weisstein, [*Pythagorean
Triple*](https://mathworld.wolfram.com/PythagoreanTriple.html), equations (30)–(32), for the
square-argument formula expressed by the corresponding triangle count. Here the axes are included
and signs and order are retained; the representation-count form is derived here from Jacobi's
two-square formula. -/
public theorem representationNumber_two_square_arg {n : ℕ} (hn : n ≠ 0) :
    representationNumber 2 (n ^ 2) =
      4 * ∏ p ∈ n.primeFactors with p % 4 = 1, (2 * n.factorization p + 1) := by
  have hm (a b : ℕ) (h : a.Coprime b) : divChiSum ((a * b) ^ 2) =
      divChiSum (a ^ 2) * divChiSum (b ^ 2) := by
    rw [mul_pow, divChiSum_mul_of_coprime (h.pow 2 2)]
  have H := Nat.multiplicative_factorization (fun a ↦ divChiSum (a ^ 2)) hm
    (by simpa using divChiSum_one) hn
  rw [Nat.prod_factorization_eq_prod_primeFactors] at H
  have localFactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      divChiSum ((p ^ n.factorization p) ^ 2) =
        if p % 4 = 1 then ((2 * n.factorization p + 1 : ℕ) : ℤ) else 1 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    rw [← pow_mul, mul_comm (n.factorization p)]
    by_cases hs : p % 4 = 1
    · rw [ite_eq_left hs, divChiSum_prime_pow_split hprime hs]
    rw [ite_eq_right hs]
    by_cases htwo : p = 2
    · subst p; exact divChiSum_prime_pow_two _
    have ho := Nat.odd_iff.mp (hprime.odd_of_ne_two htwo)
    rw [divChiSum_prime_pow_inert hprime (by omega), ite_eq_left (even_two_mul _)]
  have J := representationNumber_two_jacobi_count (n ^ 2) (Nat.pos_of_ne_zero (pow_ne_zero 2 hn))
  change (representationNumber 2 (n ^ 2) : ℤ) = 4 * divChiSum (n ^ 2) at J
  change divChiSum (n ^ 2) = _ at H
  rw [H, Finset.prod_congr rfl localFactor, ← Finset.prod_filter] at J
  exact_mod_cast J

end SumSquares
