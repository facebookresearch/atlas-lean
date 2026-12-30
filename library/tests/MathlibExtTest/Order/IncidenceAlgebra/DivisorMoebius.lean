/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.IncidenceAlgebra.DivisorMoebius

@[expose] public section

open IncidenceAlgebra MathlibExt.Order.IncidenceAlgebra.DivisorMoebius

namespace MathlibExtTest.Order.IncidenceAlgebra.DivisorMoebius

-- The endpoints need not be coprime to their quotient.
example :
    mu ℤ (α := Multiset Nat.Primes) (6 : ℕ+).factorMultiset (12 : ℕ+).factorMultiset = -1 := by
  rw [mu_of_divisor_order, ite_eq_left (by decide)]
  exact ArithmeticFunction.moebius_apply_prime Nat.prime_two

-- A repeated prime in the quotient gives zero even on a nonempty interval.
example :
    mu ℤ (α := Multiset Nat.Primes) (6 : ℕ+).factorMultiset (24 : ℕ+).factorMultiset = 0 := by
  rw [mu_of_divisor_order, ite_eq_left (by decide)]
  exact ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)

-- Truncated division would give 2, but there is no interval.
example :
    mu ℤ (α := Multiset Nat.Primes) (6 : ℕ+).factorMultiset (15 : ℕ+).factorMultiset = 0 := by
  rw [mu_of_divisor_order, ite_eq_right (by decide)]

example (a : ℕ+) : mu ℤ (α := Multiset Nat.Primes) a.factorMultiset a.factorMultiset = 1 := by
  rw [mu_of_divisor_order, ite_eq_left (dvd_refl _), Nat.div_self a.pos,
    ArithmeticFunction.moebius_apply_one]

end MathlibExtTest.Order.IncidenceAlgebra.DivisorMoebius
