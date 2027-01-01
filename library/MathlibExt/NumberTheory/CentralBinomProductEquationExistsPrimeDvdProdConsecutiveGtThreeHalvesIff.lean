/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.CentralBinomProductEquationNineFifths
import MathlibExt.NumberTheory.ConsecutiveTwoThreePowers

/-!
# A prime factor above `3m/2` in a product of consecutive integers

For `0 < m < n`, the product `n (n + 1) ⋯ (n + m - 1)` has a prime divisor `p > 3m/2` unless
`(n, m)` is `(3, 2)`, `(8, 2)` or `(6, 5)`.

For `m > 2` and `n + m ≥ 150` there is even a prime divisor above `9m/5`
(`exists_prime_dvd_prod_consecutive_gt_nine_fifths`), and a finite check covers `m > 2` and
`n + m < 150`. For `m = 1` any prime divisor of `n` will do. For `m = 2` the claim is that `n` and
`n + 1` have no prime divisor above `3` only for `n = 3` and `n = 8`, which follows from the list
of consecutive powers of two and three.

## References

* Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
  INTEGERS 26 (2026), Article A26 (arXiv 2406.10404), Lemma 5, quoting Hanson.
-/

namespace MetaMathlibExt

open Finset

/-- The primes below `150`. -/
private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

private lemma prime_of_mem_smallPrimes : ∀ p ∈ smallPrimes, p.Prime := by
  norm_num [smallPrimes]

/-- The finite check for `2 < m < n` and `n + m < 150`, apart from `(n, m) = (6, 5)`: the last
factor `n + m - 1` leaves a remainder below `m` modulo some prime `p > 3m/2`, so that one of the
`m` factors is a multiple of `p`. -/
private lemma exists_mod_lt : ∀ m < 75, ∀ n < 150, 2 < m ∧ m < n ∧ n + m < 150 ∧
    (n, m) ≠ (6, 5) → ∃ p ∈ smallPrimes, 3 * m < 2 * p ∧ (n + m - 1) % p < m := by
  decide +kernel

/-- If `u > 1` is odd, `v > 1` differs from it by one, and neither has a prime divisor above `3`,
then `u` is a power of three and `v` is a power of two. -/
private lemma exists_eq_pow_of_consecutive {u v : ℕ} (hu : 1 < u) (hv : 1 < v) (hu2 : ¬ 2 ∣ u)
    (huv : v = u + 1 ∨ u = v + 1) (h : ∀ p, p.Prime → p ∣ u ∨ p ∣ v → p ≤ 3) :
    ∃ k l, u = 3 ^ k ∧ v = 2 ^ l := by
  have hu' := Nat.eq_prime_pow_of_unique_prime_dvd (n := u) (p := 3) (by omega) fun {p} hp hpu ↦ by
    have h3 := h p hp (.inl hpu)
    have h2 := hp.two_le
    have : p ≠ 2 := by rintro rfl; exact hu2 hpu
    omega
  have hu3 : 3 ∣ u := by
    rw [hu']
    refine dvd_pow_self 3 fun h0 ↦ ?_
    rw [h0, pow_zero] at hu'
    omega
  have hv' := Nat.eq_prime_pow_of_unique_prime_dvd (n := v) (p := 2) (by omega) fun {p} hp hpv ↦ by
    have h3 := h p hp (.inr hpv)
    have h2 := hp.two_le
    have : p ≠ 3 := by rintro rfl; omega
    omega
  exact ⟨_, _, hu', hv'⟩

/-- If `n > 2` and neither `n` nor `n + 1` has a prime divisor above `3`, then `n = 3` or
`n = 8`. -/
private lemma eq_three_or_eq_eight {n : ℕ} (hn : 2 < n)
    (h : ∀ p, p.Prime → p ∣ n ∨ p ∣ n + 1 → p ≤ 3) : n = 3 ∨ n = 8 := by
  obtain ⟨k, l, hkl⟩ : ∃ k l, 2 ^ l = 3 ^ k + 1 ∧ n = 3 ^ k ∨ 3 ^ k = 2 ^ l + 1 ∧ n = 2 ^ l := by
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, l, hk, hl⟩ := exists_eq_pow_of_consecutive (u := n + 1) (v := n) (by omega)
        (by omega) (by omega) (.inr rfl) fun p hp hpn ↦ h p hp hpn.symm
      exact ⟨k, l, .inr ⟨by omega, hl⟩⟩
    · obtain ⟨k, l, hk, hl⟩ := exists_eq_pow_of_consecutive (u := n) (v := n + 1) (by omega)
        (by omega) h2 (.inl rfl) h
      exact ⟨k, l, .inl ⟨by omega, hk⟩⟩
  have hmem := (Nat.consecutive_two_three_powers l k).1 (hkl.imp And.left And.left)
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- In the three exceptional cases every prime divisor of the product is at most `3m/2`. -/
private lemma two_mul_le_of_exceptional {n m p : ℕ}
    (h : (n, m) = (3, 2) ∨ (n, m) = (8, 2) ∨ (n, m) = (6, 5)) (hp : p.Prime)
    (hd : p ∣ ∏ i ∈ range m, (n + i)) : 2 * p ≤ 3 * m := by
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
  have hle : p ≤ n + i := by
    refine Nat.le_of_dvd ?_ hpi
    simp only [Prod.mk.injEq] at h
    omega
  have key : ∀ x ∈ ({(3, 2), (8, 2), (6, 5)} : Finset (ℕ × ℕ)), ∀ i < x.2, ∀ p ≤ x.1 + i,
      p.Prime → p ∣ x.1 + i → 2 * p ≤ 3 * x.2 := by
    decide
  exact key (n, m) (by simpa using h) i (mem_range.1 hi) p hle hp hpi

/-- **Hanson's theorem on a prime factor above $3m/2$ in consecutive integers.** Let $m$ and $n$
be natural numbers with $0 < m < n$. The product $n(n+1)\cdots(n+m-1)$ has a prime divisor $p$
with $p > 3m/2$ if and only if $(n, m)$ is none of the pairs $(3, 2)$, $(8, 2)$ and $(6, 5)$
(the products $3 \cdot 4$, $8 \cdot 9$ and $6 \cdot 7 \cdot 8 \cdot 9 \cdot 10$).

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Lemma 5 (`integers-2026-A26-lem-5`), quoting Hanson. -/
public theorem exists_prime_dvd_prod_consecutive_gt_three_halves_iff (n m : ℕ)
    (hm : 0 < m) (hmn : m < n) :
    (∃ p, p.Prime ∧ p ∣ ∏ i ∈ range m, (n + i) ∧ 3 * m < 2 * p) ↔
      (n, m) ≠ (3, 2) ∧ (n, m) ≠ (8, 2) ∧ (n, m) ≠ (6, 5) := by
  refine ⟨fun ⟨p, hp, hd, hlt⟩ ↦ ?_, fun ⟨h32, h82, h65⟩ ↦ ?_⟩
  · by_contra hc
    have := two_mul_le_of_exceptional (by tauto) hp hd
    omega
  have of_dvd {p i : ℕ} (hp : p.Prime) (hi : i < m) (hpi : p ∣ n + i) (hlt : 3 * m < 2 * p) :
      ∃ p, p.Prime ∧ p ∣ ∏ i ∈ range m, (n + i) ∧ 3 * m < 2 * p :=
    ⟨p, hp, hpi.trans (dvd_prod_of_mem (n + ·) (mem_range.2 hi)), hlt⟩
  obtain rfl | rfl | hm2 : m = 1 ∨ m = 2 ∨ 2 < m := by omega
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact of_dvd (i := 0) hp one_pos hpn (by have := hp.two_le; omega)
  · by_contra! hc
    have h := eq_three_or_eq_eight hmn fun p hp hpn ↦ by
      by_contra! h3
      obtain ⟨q, hq, hqd, hlt⟩ := hpn.elim
        (fun hpn ↦ of_dvd (i := 0) hp two_pos hpn (by omega))
        (fun hpn ↦ of_dvd (i := 1) hp one_lt_two hpn (by omega))
      exact (hc q hq hqd).not_gt hlt
    rcases h with rfl | rfl
    · exact h32 rfl
    · exact h82 rfl
  rcases le_or_gt 150 (n + m) with h150 | h150
  · obtain ⟨p, hp, hd, hlt⟩ := exists_prime_dvd_prod_consecutive_gt_nine_fifths n m hm2 hmn h150
    exact ⟨p, hp, hd, by omega⟩
  · obtain ⟨p, hp, hlt, hmod⟩ := exists_mod_lt m (by omega) n (by omega) ⟨hm2, hmn, h150, h65⟩
    refine of_dvd (i := m - 1 - (n + m - 1) % p) (prime_of_mem_smallPrimes p hp) (by omega) ?_ hlt
    rw [show n + (m - 1 - (n + m - 1) % p) = n + m - 1 - (n + m - 1) % p by omega]
    exact Nat.dvd_sub_mod _

end MetaMathlibExt
