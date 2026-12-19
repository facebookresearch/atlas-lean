/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import MathlibExt.NumberTheory.WieferichOrder

/-!
# Repeated prime factors of prime-length repunits

## References

* Keith Conrad, [*Wieferich primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/wieferich-primes.pdf#page=6),
  February 2025, §5, Theorem 5.7, p. 6.
-/

namespace Nat

open Finset

private theorem pow_cast_eq_one_iff {a q m : ℕ} (ha : 1 ≤ a) :
    (a : ZMod m) ^ q = 1 ↔ m ∣ a ^ q - 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff,
    ← Nat.modEq_iff_dvd' (one_le_pow₀ ha)]
  exact ⟨ModEq.symm, ModEq.symm⟩

/-- **Repeated prime factors of a prime-length repunit.** For $a\ge2$ and distinct primes $p,q$,
write $R=(a^q-1)/(a-1)$. Then $p^2\mid R$ if and only if $p\mid R$ and
$a^{p-1}\equiv1\pmod{p^2}$. Either condition implies $q\mid p-1$.

Source: Keith Conrad, [*Wieferich primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/wieferich-primes.pdf#page=6),
Theorem 5.7, p. 6. -/
public theorem sq_dvd_prime_length_repunit_iff {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 2 ≤ a) :
    let R := (a ^ q - 1) / (a - 1)
    (p ^ 2 ∣ R ↔ p ∣ R ∧ a ^ (p - 1) ≡ 1 [MOD p ^ 2]) ∧ (p ^ 2 ∣ R → q ∣ p - 1) := by
  intro R
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hR : R = ∑ i ∈ range q, a ^ i := (Nat.geomSum_eq ha q).symm
  have he : R * (a - 1) = a ^ q - 1 := by rw [hR, geom_sum_mul_of_one_le (by omega)]
  have hd : p ∣ p ^ 2 := dvd_pow_self p (by decide)
  by_cases hpr : p ∣ R
  · have hpow : (a : ZMod p) ^ q = 1 := (pow_cast_eq_one_iff (by omega)).mpr
        (he ▸ dvd_mul_of_dvd_left hpr _)
    have ha₀ : (a : ZMod p) ≠ 0 := by
      intro hz; simp [hz, zero_pow hq.ne_zero] at hpow
    have ha₁ : (a : ZMod p) ≠ 1 := by
      intro h
      have hz := (ZMod.natCast_eq_zero_iff R p).mpr hpr
      rw [hR, Nat.cast_sum] at hz
      simp only [Nat.cast_pow, h, one_pow, sum_const, card_range, nsmul_one] at hz
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp hz))
    have hcop : p.Coprime (a - 1) := hp.coprime_iff_not_dvd.mpr fun h ↦ ha₁ <| by
      have H := (Nat.modEq_iff_dvd' (show 1 ≤ a by omega)).mpr h
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr H.symm
    have hord := orderOf_eq_prime hpow ha₁
    have hD : q ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one ha₀
    have hlift := MetaMathlibExt.pow_sub_one_modEq_one_sq_iff_orderOf_eq hp
        ((ZMod.natCast_eq_zero_iff a p).not.mp ha₀)
    refine ⟨⟨fun h₂ ↦ ⟨hpr, ?_⟩, fun h ↦ ?_⟩, fun _ ↦ hD⟩
    · have hp2 : (a : ZMod (p ^ 2)) ^ q = 1 := (pow_cast_eq_one_iff (by omega)).mpr
          (he ▸ dvd_mul_of_dvd_left h₂ _)
      have H := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hp2).trans hD)
      simpa using (ZMod.natCast_eq_natCast_iff (a ^ (p - 1)) 1 (p ^ 2)).mp (by simpa using H)
    · have ho := (hlift.mp h.2).trans hord
      apply (hcop.pow_left 2).dvd_of_dvd_mul_right
      rw [he, ← pow_cast_eq_one_iff (by omega), ← orderOf_dvd_iff_pow_eq_one, ho]
  · exact ⟨⟨fun h ↦ (hpr (hd.trans h)).elim, fun h ↦ (hpr h.1).elim⟩,
      fun h ↦ (hpr (hd.trans h)).elim⟩

end Nat
