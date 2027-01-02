/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Caps
import Mathlib.Tactic.Linarith

/-!
# Prime tests on intervals and on lists of divisors

A factorial gcd keeps every prime, even if the test limit is small.
In the other direction the same test certifies primality for numbers
between two and the square of the limit, inclusively.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- Require coprimality to the factorial at the smaller of `limit`
and the predecessor, so primes at or below the limit are retained. -/
def sieve (limit p : ℕ) : Bool :=
  Nat.gcd p (Nat.factorial (min limit (p - 1))) == 1

/-- A prime passes at every limit by `Nat.Prime.coprime_factorial_of_lt`. -/
theorem sieve_prime {p : ℕ} (hp : p.Prime) (limit : ℕ) : sieve limit p = true := by
  have ht := hp.pos
  exact beq_iff_eq.mpr (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one

/-- For `2 ≤ p ≤ limit ^ 2`, the factorial gcd suffices for
primality by `Nat.minFac_sq_le_self` and `Nat.coprime_factorial_iff`. -/
theorem prime_of_sieve {p limit : ℕ} (hp : 2 ≤ p) (hl : p ≤ limit ^ 2)
    (he : sieve limit p = true) : p.Prime := by
  have ht := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp
    (Nat.coprime_iff_gcd_eq_one.mpr (beq_iff_eq.mp he))
  by_contra hn
  have := Nat.minFac_sq_le_self (by omega) hn
  rcases lt_or_ge limit (p - 1) with ha | ha
  · rw [min_eq_left ha.le] at ht
    nlinarith
  rw [min_eq_right ha] at ht
  nlinarith [show p ≤ p.minFac by omega]

end MetaMathlibExt.OddPerfectSupport
