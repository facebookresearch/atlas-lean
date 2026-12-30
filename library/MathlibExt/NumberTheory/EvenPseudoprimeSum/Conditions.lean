/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeWieferich
public import MathlibExt.NumberTheory.EvenPseudoprimeResidueSixteen
import Mathlib.FieldTheory.Finite.Basic

/-!
# Primes that can divide an even pseudoprime

For odd prime divisors the order of two is odd. Below a power of two
we can therefore test the exponent obtained from `p - 1` by dividing
by its greatest common divisor with that power. The exponent is odd
and still a multiple of the order.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

/-- Conditions on an odd prime divisor supplied by
`MetaMathlibExt.evenPseudoprime_modEq_and_orderOf_odd`. -/
structure Allowed (p : ℕ) : Prop where
  /-- The number `p` is prime. -/
  prime : p.Prime
  /-- The prime is greater than two. -/
  gt : 2 < p
  /-- The order of two is odd. -/
  odd : Odd (orderOf (2 : ZMod p))
  /-- The residue is one or minus one modulo eight. -/
  residue : p % 8 = 1 ∨ p % 8 = 7

variable {p B e : ℕ}

/-- Restate `orderOf_dvd_iff_pow_eq_one` as a test on natural number
remainders for moduli greater than one. -/
theorem order_dvd_iff (hp : 1 < p) :
    orderOf (2 : ZMod p) ∣ e ↔ 2 ^ e % p = 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  have h := ZMod.natCast_eq_natCast_iff (2 ^ e) 1 p
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hp] using h

/-- For allowed primes, `ZMod.orderOf_dvd_card_sub_one` gives a
divisor of `p - 1`. -/
theorem Allowed.dvd (hp : Allowed p) : orderOf (2 : ZMod p) ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp.prime⟩
  apply ZMod.orderOf_dvd_card_sub_one
  exact ((ZMod.isUnit_iff_coprime 2 p).mpr
    (Nat.coprime_two_left.mpr (hp.prime.eq_two_or_odd'.resolve_left hp.gt.ne'))).ne_zero

/-- For allowed primes below `2^B`, the quotient of `p - 1` by the
greatest common divisor with `2^B` is odd, is divisible by the order, and
gives remainder one as an exponent of two modulo `p`. -/
theorem powCriterion (hp : Allowed p) (hlt : p < 2 ^ B) :
    let m := (p - 1) / Nat.gcd (p - 1) (2 ^ B)
    orderOf (2 : ZMod p) ∣ m ∧ Odd m ∧ 2 ^ m % p = 1 := by
  let g := Nat.gcd (p - 1) (2 ^ B)
  have hg : g ∣ p - 1 := Nat.gcd_dvd_left _ _
  have hg' : g ∣ 2 ^ B := Nat.gcd_dvd_right _ _
  have hc := ((Nat.coprime_two_right.mpr hp.odd).pow_right B).of_dvd_right hg'
  have hd := Nat.dvd_div_of_mul_dvd (hc.symm.mul_dvd_of_dvd_of_dvd hg hp.dvd)
  refine ⟨hd, ?_, (order_dvd_iff hp.prime.one_lt).mp hd⟩
  have hpos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hp.prime.one_lt)
  have hlt' : g < 2 ^ B := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.prime.one_lt) hg).trans_lt
    ((Nat.sub_le _ _).trans_lt hlt)
  have he : g * (2 ^ B / g) = 2 ^ B := Nat.mul_div_cancel' hg'
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.div_dvd_of_dvd hg')
  have ha' : a ≠ 0 := by
    intro h
    rw [ha, h, pow_zero, mul_one] at he
    exact hlt'.ne he
  exact Nat.coprime_two_right.mp ((Nat.coprime_div_gcd_div_gcd hpos).of_dvd_right
    (show 2 ∣ 2 ^ B / g by rw [ha]; exact dvd_pow_self 2 ha'))

end MathlibExt.NumberTheory.EvenPseudoprimeSum
