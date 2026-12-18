/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.NumberTheory.EvenPseudoprime
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Prime factors of even pseudoprimes

An even pseudoprime is an even `N > 2` with `2 ^ N ≡ 2 [MOD N]`
(`MathlibExt.NumberTheory.IsEvenPseudoprime`). If an odd prime `p` divides `N`, the order `o` of
`2` modulo `p` is odd, `N ≡ p [MOD p * o]`, `p % 8 = 1 ∨ p % 8 = 7`, and `14 * p ≤ N`.
If `p ^ 2 ∣ N` for a prime `p`, then `p` is a
Wieferich prime, `2 ^ (p - 1) ≡ 1 [MOD p ^ 2]`, and `p ≥ 3511`
(`MetaMathlibExt.evenPseudoprime_wieferich_of_sq_dvd`).

## Proof outline for square prime divisors

* `p ≠ 2`: otherwise `4 ∣ N`, so `2 ≡ 2 ^ N ≡ 0 [MOD 4]` since `N ≥ 2`.
* Cancelling the unit `2` gives `2 ^ (N - 1) ≡ 1 [MOD p ^ 2]`, and Euler's theorem gives
  `2 ^ (p * (p - 1)) ≡ 1 [MOD p ^ 2]`. So the order of `2` modulo `p ^ 2` divides `N - 1` and
  `p * (p - 1)`. As `p ∣ N`, the order is coprime to `p`, so it divides `p - 1`.
* `N` is even, so `2 ≡ 2 ^ N` is a square modulo `p`, and the second supplement to quadratic
  reciprocity (`ZMod.exists_sq_eq_two_iff`) gives `p % 8 = 1 ∨ p % 8 = 7`.
* A kernel computation shows that no `n < 3511` with `n % 8 = 1 ∨ n % 8 = 7` satisfies
  `2 ^ (n - 1) % n ^ 2 = 1`. Among `1 ≤ n < 3511`, only the Wieferich prime `1093` satisfies
  `2 ^ (n - 1) % n ^ 2 = 1`, and `1093 % 8 = 5`.

## References

* Xuyan Cheng, Paul Kinlaw and Duc Nguyen, *The Reciprocal Sum of Even Pseudoprimes*,
  Journal of Integer Sequences 29 (2026), Article 26.1.3, pp. 1–13, Lemma 2, p. 2
  (proof on p. 3), and Lemma 5, p. 3.
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Kinlaw/kinlaw11.pdf
* The odd-prime argument reuses `EvenPseudoprimeWieferich.mod_eight_of_dvd`
  (via Mathlib's `ZMod.exists_sq_eq_two_iff`) and `EvenPseudoprimeWieferich.ne_two_of_sq_dvd`.
-/

public section

namespace MetaMathlibExt

namespace EvenPseudoprimeWieferich

open MathlibExt.NumberTheory

set_option maxRecDepth 20000 in
/-- No `n < 3511` with `n % 8 = 1 ∨ n % 8 = 7` satisfies `2 ^ (n - 1) % n ^ 2 = 1`, checked by
the kernel (`decide +kernel`, with arbitrary-precision arithmetic on numerals). -/
private theorem two_pow_sub_one_mod_sq_ne_one_of_lt :
    ∀ n < 3511, n % 8 = 1 ∨ n % 8 = 7 → 2 ^ (n - 1) % n ^ 2 ≠ 1 := by
  decide +kernel

/-- `p ≠ 2` whenever `p ^ 2` divides an even pseudoprime `N`: otherwise `4 ∣ N`, so
`2 ≡ 2 ^ N ≡ 0 [MOD 4]` since `N ≥ 2`. -/
private theorem ne_two_of_sq_dvd {N p : ℕ} (hN : IsEvenPseudoprime N) (hpN : p ^ 2 ∣ N) :
    p ≠ 2 := by
  rintro rfl
  have h := hN.modeq.of_dvd hpN
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by have := hN.two_lt; omega⟩
  rw [Nat.ModEq, pow_add] at h
  norm_num at h

/-- `2 ^ (N - 1) = 1` in `ZMod m` for an even pseudoprime `N` and `m ∣ N` coprime to `2`. -/
private theorem two_pow_sub_one_eq_one_of_dvd {N m : ℕ} (hN : IsEvenPseudoprime N)
    (hm : Nat.Coprime 2 m) (hmN : m ∣ N) : (2 : ZMod m) ^ (N - 1) = 1 := by
  -- Cancelling the unit `2` in `2 ^ N ≡ 2 [MOD m]`.
  have h : 2 * 2 ^ (N - 1) ≡ 2 * 1 [MOD m] := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_of_lt hN.two_lt), mul_one]
    exact hN.modeq.of_dvd hmN
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.cancel_left_of_coprime hm.symm)

/-- Every odd prime whose square divides an even pseudoprime `N` is a Wieferich prime: the order
of `2` modulo `p ^ 2` divides both `N - 1` and `p * (p - 1)`, and it is coprime to `p`. -/
private theorem pow_sub_one_modEq_one_of_sq_dvd {N p : ℕ} (hN : IsEvenPseudoprime N)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p ^ 2 ∣ N) : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have hN1 : 1 ≤ N := by have := hN.two_lt; omega
  have hcop : Nat.Coprime 2 (p ^ 2) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_right 2
  -- Euler's theorem, with `φ (p ^ 2) = p * (p - 1)`.
  have heuler : 2 ^ (p * (p - 1)) ≡ 1 [MOD p ^ 2] := by
    have ht : Nat.totient (p ^ 2) = p * (p - 1) := by
      rw [Nat.totient_prime_pow hp two_pos, show 2 - 1 = 1 from rfl, pow_one]
    simpa [ht] using Nat.ModEq.pow_totient hcop
  have hord₁ : orderOf (2 : ZMod (p ^ 2)) ∣ N - 1 :=
    orderOf_dvd_of_pow_eq_one (two_pow_sub_one_eq_one_of_dvd hN hcop hpN)
  have hord₂ : orderOf (2 : ZMod (p ^ 2)) ∣ p * (p - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr heuler
  -- `p ∣ N`, so `p` does not divide `N - 1`.
  have hcopN : Nat.Coprime (N - 1) p := by
    refine Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_)
    have h1 : p ∣ N - (N - 1) := Nat.dvd_sub ((dvd_pow_self p two_ne_zero).trans hpN) h
    rw [Nat.sub_sub_self hN1] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hord : orderOf (2 : ZMod (p ^ 2)) ∣ p - 1 :=
    (Nat.Coprime.coprime_dvd_left hord₁ hcopN).dvd_of_dvd_mul_left hord₂
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using orderOf_dvd_iff_pow_eq_one.mp hord

/-- Every odd prime `p` dividing an even pseudoprime `N` satisfies `p % 8 = 1 ∨ p % 8 = 7`: since
`N` is even, `2 ≡ 2 ^ N` is a square modulo `p`. -/
private theorem mod_eight_of_dvd {N p : ℕ} (hN : IsEvenPseudoprime N) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpN : p ∣ N) : p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  refine (ZMod.exists_sq_eq_two_iff hp2).mp ?_
  obtain ⟨m, hm⟩ := hN.even
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hN.modeq.of_dvd hpN)
  push_cast at h
  exact ⟨2 ^ m, by rw [← pow_add, ← hm, h]⟩

end EvenPseudoprimeWieferich

/-- **Square prime factors of even pseudoprimes are Wieferich primes.** Let $N$ be an even
pseudoprime and $p$ a prime with $p^2 \mid N$. Then $p$ is a Wieferich prime, that is
$2^{p-1} \equiv 1 \pmod{p^2}$, and $p \ge 3511$.

Source: Cheng, Kinlaw and Nguyen, *The Reciprocal Sum of Even Pseudoprimes*, Journal of
Integer Sequences 29 (2026), Article 26.1.3, Lemma 5 (`jis-2026-26.1.3-lem-5`). -/
theorem evenPseudoprime_wieferich_of_sq_dvd {N p : ℕ}
    (hN : MathlibExt.NumberTheory.IsEvenPseudoprime N) (hp : p.Prime) (hpN : p ^ 2 ∣ N) :
    2 ^ (p - 1) ≡ 1 [MOD p ^ 2] ∧ 3511 ≤ p := by
  have hp2 := EvenPseudoprimeWieferich.ne_two_of_sq_dvd hN hpN
  have hwief := EvenPseudoprimeWieferich.pow_sub_one_modEq_one_of_sq_dvd hN hp hp2 hpN
  refine ⟨hwief, ?_⟩
  by_contra hlt
  refine EvenPseudoprimeWieferich.two_pow_sub_one_mod_sq_ne_one_of_lt p (by omega)
    (EvenPseudoprimeWieferich.mod_eight_of_dvd hN hp hp2
      ((dvd_pow_self p two_ne_zero).trans hpN)) ?_
  rw [hwief, Nat.mod_eq_of_lt (Nat.one_lt_pow two_ne_zero hp.one_lt)]

/-- **Odd prime divisors of an even pseudoprime.** Let $N$ be an even pseudoprime and $p$ an
odd prime dividing $N$, and write $\ell_2(p)$ for the multiplicative order of $2$ modulo $p$.
Then $N \equiv p \pmod{p\,\ell_2(p)}$, $\ell_2(p)$ is odd, $p \equiv 1$ or $7 \pmod 8$, and
$14p \le N$.

Source: Cheng, Kinlaw and Nguyen, *The Reciprocal Sum of Even Pseudoprimes*, Journal of
Integer Sequences 29 (2026), Article 26.1.3, Lemma 2 (`jis-2026-26.1.3-lem-2`). -/
theorem
evenPseudoprime_modEq_and_orderOf_odd {N p : ℕ} (hN : MathlibExt.NumberTheory.IsEvenPseudoprime N)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p ∣ N) :
    N ≡ p [MOD p * orderOf (2 : ZMod p)] ∧ Odd (orderOf (2 : ZMod p)) ∧
      (p % 8 = 1 ∨ p % 8 = 7) ∧ 14 * p ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  have hNgt := hN.two_lt
  have hpgt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hN1 : 1 ≤ N := by omega
  have hp1 : 1 ≤ p := by omega
  have hpodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  have hcop₂ : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hpodd
  let o := orderOf (2 : ZMod p)
  have hoN : o ∣ N - 1 := orderOf_dvd_of_pow_eq_one <|
    EvenPseudoprimeWieferich.two_pow_sub_one_eq_one_of_dvd hN hcop₂ hpN
  have hop : o ∣ p - 1 :=
    ZMod.orderOf_dvd_card_sub_one ((ZMod.isUnit_iff_coprime 2 p).mpr hcop₂).ne_zero
  have hoddN : Odd (N - 1) := by
    have he := Nat.even_iff.mp hN.even
    rw [Nat.odd_iff]
    omega
  have hodd : Odd o := by
    obtain ⟨k, hk⟩ := hoN
    rw [hk] at hoddN
    exact (Nat.odd_mul.mp hoddN).1
  have hcop : p.Coprime o := by
    refine (hp.coprime_iff_not_dvd).mpr fun h => ?_
    have := Nat.le_of_dvd (show 0 < p - 1 by omega) (h.trans hop)
    omega
  have hmodN : N ≡ 1 [MOD o] := by
    simpa only [Nat.sub_add_cancel hN1, zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr hoN).add (Nat.ModEq.refl 1)
  have hmodp : p ≡ 1 [MOD o] := by
    simpa only [Nat.sub_add_cancel hp1, zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr hop).add (Nat.ModEq.refl 1)
  have hmod : N ≡ p [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr hpN).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  refine ⟨(Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod, hmodN.trans hmodp.symm⟩,
    hodd, EvenPseudoprimeWieferich.mod_eight_of_dvd hN hp hp2 hpN, ?_⟩
  obtain ⟨q, hq⟩ := hpN
  have hqN : q ∣ N := hq ▸ dvd_mul_left q p
  have heq : Even q := (Nat.even_mul.mp (hq ▸ hN.even)).resolve_left
    (Nat.not_even_iff_odd.mpr hpodd)
  -- The even cofactor is not divisible by 4, 3, or 5.
  have hq4 : ¬ 4 ∣ q := fun h =>
    EvenPseudoprimeWieferich.ne_two_of_sq_dvd hN (show 2 ^ 2 ∣ N from h.trans hqN) rfl
  have hq3 : ¬ 3 ∣ q := fun h => by
    have hr := EvenPseudoprimeWieferich.mod_eight_of_dvd hN (by decide : Nat.Prime 3)
      (by decide) (h.trans hqN)
    omega
  have hq5 : ¬ 5 ∣ q := fun h => by
    have hr := EvenPseudoprimeWieferich.mod_eight_of_dvd hN (by decide : Nat.Prime 5)
      (by decide) (h.trans hqN)
    omega
  -- If q = 2, the two exponent divisibilities force the order of 2 to be one.
  have hq2 : q ≠ 2 := by
    intro h
    have hdiff : N - 1 - 2 * (p - 1) = 1 := by rw [hq, h]; omega
    have ho1 : o ∣ 1 := hdiff ▸ Nat.dvd_sub hoN (dvd_mul_of_dvd_right hop 2)
    have he : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho1)
    have hcast : ((2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by exact_mod_cast he
    have hm := (ZMod.natCast_eq_natCast_iff' 2 1 p).mp hcast
    rw [Nat.mod_eq_of_lt hpgt, Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
    omega
  have hqge : 14 ≤ q := by
    by_contra! hqsmall
    have hqe := Nat.even_iff.mp heq
    rw [Nat.dvd_iff_mod_eq_zero] at hq3 hq4 hq5
    interval_cases q <;> omega
  rw [hq, Nat.mul_comm 14 p]
  exact Nat.mul_le_mul_left p hqge

end MetaMathlibExt
