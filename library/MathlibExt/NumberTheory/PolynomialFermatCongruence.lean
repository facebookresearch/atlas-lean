/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Prime.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Polynomial Fermat congruence characterizes primes

The unreduced polynomial identity used in the AKS primality test is an
identity over `ZMod n`, not in a quotient by a polynomial. The variable is
unrestricted, so the congruence compares every coefficient.

This module proves `Nat.prime_iff_polynomial_fermat_congruence`: for `n ≥ 2`
and an integer `a` coprime to `n`, the number `n` is prime if and only if
`(X + a)^n = X^n + a` holds in `Polynomial (ZMod n)`.

Source: M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*, Ann. of Math. 160 (2004),
781–793, [Lemma 2.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p12.pdf).
-/

namespace Nat

/-- **Polynomial Fermat congruence characterizes primes.** For `n ≥ 2` and an integer `a`
coprime to `n`, the number `n` is prime if and only if `(X + a)^n ≡ X^n + a (mod n)`.
The equality in `Polynomial (ZMod n)` expresses congruence of every coefficient over the
integers, with no reduction by a polynomial in `X`.

Source: M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*, Ann. of Math. 160 (2004),
781–793, [Lemma 2.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p12.pdf).
-/
public theorem prime_iff_polynomial_fermat_congruence (n : ℕ) (a : ℤ)
    (hn : 2 ≤ n) (ha : Int.gcd a (n : ℤ) = 1) :
    n.Prime ↔
      ((Polynomial.X : Polynomial (ZMod n)) + Polynomial.C (a : ZMod n)) ^ n =
        Polynomial.X ^ n + Polynomial.C (a : ZMod n) := by
  constructor
  · intro hp
    have := Fact.mk hp
    rw [← ZMod.expand_card, map_add, Polynomial.expand_X, Polynomial.expand_C]
  · intro heq
    by_contra hnp
    obtain ⟨m, hmdvd, hm1, hmn⟩ := Nat.exists_dvd_of_not_prime hn hnp
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hmdvd
      omega
    have hm2 : 2 ≤ m := by omega
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    have hqn : q ∣ n := dvd_trans hqm hmdvd
    have hq2 := hq.two_le
    have hn0 : 0 < n := by omega
    have hmpos : 0 < m := by omega
    have hqm_le : q ≤ m := Nat.le_of_dvd hmpos hqm
    have hmn_le : m ≤ n := Nat.le_of_dvd hn0 hmdvd
    have hmn_lt : m < n := lt_of_le_of_ne hmn_le hmn
    have hqlt : q < n := lt_of_le_of_lt hqm_le hmn_lt
    have hq0 : q ≠ 0 := by omega
    have hqn' : q ≠ n := ne_of_lt hqlt
    have hcoeff := congrArg (fun p : Polynomial (ZMod n) => p.coeff q) heq
    rw [Polynomial.coeff_X_add_C_pow] at hcoeff
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, ite_eq_right hqn',
      ite_eq_right hq0, add_zero] at hcoeff
    have hdvd : (n : ℤ) ∣ a ^ (n - q) * (n.choose q : ℤ) := by
      have h0 : (((a ^ (n - q) * (n.choose q : ℤ)) : ℤ) : ZMod n) = 0 := by
        rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        exact hcoeff
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hex := hqn
    obtain ⟨t, ht⟩ := hex
    have hC : n.choose q = t * (n - 1).choose (q - 1) := by
      rw [ht, mul_comm q t, Nat.choose_mul_right hq0]
    have hD : ¬ q ∣ (n - 1).choose (q - 1) := by
      have := Fact.mk hq
      have hmod : (n - 1) % q = (q - 1) % q :=
        Nat.ModEq.sub_right hn0 hq.pos (hqn.modEq_zero_nat.trans Nat.modulus_modEq_zero.symm)
      rw [Choose.choose_modEq_choose_mod_mul_choose_div_nat.dvd_iff dvd_rfl, hmod,
        Nat.div_eq_of_lt (Nat.sub_one_lt hq0)]
      simpa using hq.ne_one
    have hqprime : _root_.Prime (q : ℤ) := by
      rw [Int.prime_iff_natAbs_prime, Int.natAbs_natCast]
      exact hq
    have htne : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      omega
    have hcancel : (q : ℤ) ∣ a ^ (n - q) * ((n - 1).choose (q - 1) : ℤ) := by
      have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast htne
      have hnt : (n : ℤ) = (q : ℤ) * (t : ℤ) := by rw [ht, Nat.cast_mul]
      have hCt : ((n.choose q : ℕ) : ℤ) = (t : ℤ) * ((n - 1).choose (q - 1) : ℤ) := by
        rw [hC, Nat.cast_mul]
      rw [hnt, hCt] at hdvd
      have hmul : (t : ℤ) * (q : ℤ) ∣ (t : ℤ) * (a ^ (n - q) * ((n - 1).choose (q - 1) : ℤ)) := by
        have h1 : (t : ℤ) * (q : ℤ) = (q : ℤ) * (t : ℤ) := mul_comm _ _
        have h2 : (t : ℤ) * (a ^ (n - q) * ((n - 1).choose (q - 1) : ℤ))
            = a ^ (n - q) * ((t : ℤ) * ((n - 1).choose (q - 1) : ℤ)) :=
          mul_left_comm _ _ _
        rw [h1, h2]
        exact hdvd
      exact (mul_dvd_mul_iff_left ht0).mp hmul
    rw [hqprime.dvd_mul] at hcancel
    rcases hcancel with hleft | hright
    · have hqa : (q : ℤ) ∣ a := hqprime.dvd_of_dvd_pow hleft
      have hqnz : (q : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr hqn
      have hgcd : q ∣ Int.gcd a (n : ℤ) := Int.dvd_gcd hqa hqnz
      rw [ha] at hgcd
      have hq1 : q = 1 := Nat.dvd_one.mp hgcd
      exact hq.ne_one hq1
    · have hnat : q ∣ (n - 1).choose (q - 1) := Int.ofNat_dvd.mp hright
      exact hD hnat

end Nat
