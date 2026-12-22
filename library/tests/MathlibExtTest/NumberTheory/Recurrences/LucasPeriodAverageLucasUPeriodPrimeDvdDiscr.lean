/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodPrimeDvdDiscr

/-!
# Tests for primes dividing the discriminant when `Q = ±1`

Concrete instances of `lucasUPeriod_prime_dvd_discr`: the `Q = -1` conclusions at
`ℓ = 2` and `ℓ = 5`, and the `Q = 1` conclusions (both the congruence disjunct and the
period (in)equalities) at `ℓ = 3` for `P ≡ 2` and `P ≡ -2`, with the period clauses
exercised at both `3 ^ 1` and the true prime power `3 ^ 2`.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodPrimeDvdDiscr

open MetaMathlibExt

private def testParamsTwoNegOne : LucasSequenceParams where
  p := 2
  q := -1
  q_ne_zero := by decide

example : (2 : ℕ) = 2 ∨ (2 : ℕ) % 4 = 1 :=
  (lucasUPeriod_prime_dvd_discr testParamsTwoNegOne 2 Nat.prime_two (by decide)).1 rfl

example : (5 : ℕ) = 2 ∨ (5 : ℕ) % 4 = 1 :=
  (lucasUPeriod_prime_dvd_discr fibonacciLucasParams 5 (by decide) (by decide)).1 rfl

private def testParamsFiveOne : LucasSequenceParams where
  p := 5
  q := 1
  q_ne_zero := by decide

example : (5 : ℤ) ≡ 2 [ZMOD 3] ∨ (5 : ℤ) ≡ -2 [ZMOD 3] :=
  ((lucasUPeriod_prime_dvd_discr testParamsFiveOne 3 (by decide) (by decide)).2 rfl).1

example : lucasUPeriod testParamsFiveOne (3 ^ 1) =
    lucasURestrictedPeriod testParamsFiveOne (3 ^ 1) :=
  (((lucasUPeriod_prime_dvd_discr testParamsFiveOne 3 (by decide) (by decide)).2 rfl).2.1
    (by decide) (by decide) 1 le_rfl)

example : lucasUPeriod testParamsFiveOne (3 ^ 2) =
    lucasURestrictedPeriod testParamsFiveOne (3 ^ 2) :=
  (((lucasUPeriod_prime_dvd_discr testParamsFiveOne 3 (by decide) (by decide)).2 rfl).2.1
    (by decide) (by decide) 2 (by decide))

private def testParamsFourOne : LucasSequenceParams where
  p := 4
  q := 1
  q_ne_zero := by decide

example : (4 : ℤ) ≡ 2 [ZMOD 3] ∨ (4 : ℤ) ≡ -2 [ZMOD 3] :=
  ((lucasUPeriod_prime_dvd_discr testParamsFourOne 3 (by decide) (by decide)).2 rfl).1

example : lucasUPeriod testParamsFourOne (3 ^ 1) =
    2 * lucasURestrictedPeriod testParamsFourOne (3 ^ 1) :=
  (((lucasUPeriod_prime_dvd_discr testParamsFourOne 3 (by decide) (by decide)).2 rfl).2.2
    (by decide) (by decide) 1 le_rfl)

example : lucasUPeriod testParamsFourOne (3 ^ 2) =
    2 * lucasURestrictedPeriod testParamsFourOne (3 ^ 2) :=
  (((lucasUPeriod_prime_dvd_discr testParamsFourOne 3 (by decide) (by decide)).2 rfl).2.2
    (by decide) (by decide) 2 (by decide))

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodPrimeDvdDiscr
