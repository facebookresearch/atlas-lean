/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Restrict prime divisors of Mersenne numbers

## References

* [PrimePages, *Mersenne Primes: History, Theorems and Lists*](https://t5k.org/mersenne/index.html), §2, Theorem Three.
-/

namespace Nat

/-- **Prime factors of a Mersenne number.** Let $p$ be an odd prime. If a prime $q$ divides
$2^p-1$, then $2$ has order $p$ modulo $q$, and $q$ is $1$ modulo $2p$ and $1$ or $7$ modulo
$8$. The whole Mersenne number need not be prime.

Source: [PrimePages, *Mersenne Primes: History, Theorems and Lists*](https://t5k.org/mersenne/index.html),
§2, Theorem Three and its order argument. -/
public theorem mersenne_prime_divisor_restrictions {p q : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hq : q.Prime) (hd : q ∣ mersenne p) : orderOf (2 : ZMod q) = p ∧
      q ≡ 1 [MOD 2 * p] ∧ (q % 8 = 1 ∨ q % 8 = 7) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hq₂ : q ≠ 2 := fun h ↦ (mersenne_odd.mpr hp.ne_zero).not_two_dvd_nat (h ▸ hd)
  have hz : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n q).symm ▸ hq₂)
  have hM := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (2 : ZMod q)^p = 1 := by
    have H := congrArg (fun n : ℕ ↦ (n : ZMod q)) (succ_mersenne p)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hM, zero_add] using H.symm
  have ho : orderOf (2 : ZMod q) = p := orderOf_eq_prime hpow (by
    intro h; exact one_ne_zero (by linear_combination h))
  have hpd := ZMod.orderOf_dvd_card_sub_one hz
  rw [ho] at hpd
  have he : 2 ∣ q - 1 := by obtain ⟨k,hk⟩ := hq.odd_of_ne_two hq₂; exact ⟨k,by omega⟩
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr (hp.odd_of_ne_two hp₂).not_two_dvd_nat
  have hboth := hc.mul_dvd_of_dvd_of_dvd he hpd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp₂
  have hs : IsSquare (2 : ZMod q) := by
    refine ⟨2^(k+1), ?_⟩
    rw [← pow_add, show k+1+(k+1) = p+1 by omega, pow_succ, hpow, one_mul]
  exact ⟨ho, ((Nat.modEq_iff_dvd' hq.one_le).mpr hboth).symm,
    (ZMod.exists_sq_eq_two_iff hq₂).mp hs⟩

end Nat
