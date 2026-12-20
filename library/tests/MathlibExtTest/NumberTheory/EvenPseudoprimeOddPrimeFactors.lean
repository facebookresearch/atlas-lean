/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeWieferich

/-! # Tests for odd prime divisors of even pseudoprimes -/

namespace MetaMathlibExt.EvenPseudoprimeOddPrimeFactorsTest

open MathlibExt.NumberTheory

-- Check the numerical hypotheses for Lehmer's example without unfolding the ATLAS predicate.
example : Even (161038 : ℕ) ∧ 2 < 161038 ∧ 2 ^ 161038 ≡ 2 [MOD 161038] := by
  decide +kernel

example : Nat.Prime 73 ∧ 73 ≠ 2 ∧ 73 ∣ 161038 := by decide

private theorem order_two_mod_73 : orderOf (2 : ZMod 73) = 9 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  intro p hp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from hd))
  decide

-- Both sides have residue 73 modulo 73 * 9.
example : (161038 : ℕ) % 657 = 73 := by decide
example : (73 : ℕ) % 657 = 73 := by decide

example : 161038 ≡ 73 [MOD 73 * orderOf (2 : ZMod 73)] ∧ Odd (orderOf (2 : ZMod 73)) ∧
    73 % 8 = 1 ∧ 14 * 73 ≤ 161038 := by
  rw [order_two_mod_73]
  decide

-- Client check through the public API; the numeric expectations above do not use this theorem.
example (hN : IsEvenPseudoprime 161038) :
    161038 ≡ 73 [MOD 657] ∧ Odd (9 : ℕ) ∧ (73 % 8 = 1 ∨ 73 % 8 = 7) ∧ 14 * 73 ≤ 161038 := by
  simpa only [order_two_mod_73] using
    evenPseudoprime_modEq_and_orderOf_odd hN (by decide : Nat.Prime 73) (by decide) (by decide)

end MetaMathlibExt.EvenPseudoprimeOddPrimeFactorsTest
