/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RoughNumbers
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Buchstab's identity for finite multisets

The change in a sifted count is partitioned by the least prime factor. The
quotient in each summand can still be divisible by that prime.
-/

namespace MetaMathlibExt
namespace Buchstab

/-- **Sifted count.** For a finite multiset $E$ of natural numbers, count the
positive elements of $E$, with multiplicity, whose prime factors all exceed $z$. -/
@[expose] public def siftedCount (E : Multiset ℕ) (z : ℕ) : ℕ :=
  (E.filter fun n => n.IsRough z).card

/-- **Sieve quotients.** Retain each element of $E$ divisible by $d$ and divide
it by $d$, preserving multiplicity. For $d=0$ the result is empty. -/
@[expose] public def sieveQuotients (E : Multiset ℕ) (d : ℕ) : Multiset ℕ :=
  if d = 0 then 0 else (E.filter fun n => d ∣ n).map (· / d)

private theorem rough_iff_lt_minFac {n z : ℕ} (hn : n ≠ 0) (h1 : n ≠ 1) :
    n.IsRough z ↔ z < n.minFac := by
  refine ⟨fun h => h.lt_of_prime_dvd (Nat.minFac_prime h1) (Nat.minFac_dvd n), ?_⟩
  exact fun hz => ⟨hn, fun _ hp hd => hz.trans_le (Nat.minFac_le_of_dvd hp.two_le hd)⟩

/-- **Sifted count via the least prime factor.** Count $1$ and each natural
number $n>1$ whose least prime factor exceeds $z$, with multiplicity. -/
public theorem siftedCount_eq_card_filter_minFac (E : Multiset ℕ) (z : ℕ) :
    siftedCount E z = (E.filter fun n => n = 1 ∨ (n ≠ 0 ∧ z < n.minFac)).card := by
  unfold siftedCount
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro n _
  by_cases h0 : n = 0
  · subst n
    simp [Nat.isRough_iff]
  by_cases h1 : n = 1
  · subst n
    simp [Nat.isRough_one]
  simp [rough_iff_lt_minFac h0 h1, h0, h1]

private theorem quotient_rough_iff {n p : ℕ} (hp : p.Prime) :
    (p ∣ n ∧ (n / p).IsRough (p - 1)) ↔ n ≠ 0 ∧ n.minFac = p := by
  constructor
  · rintro ⟨⟨m, rfl⟩, hm⟩
    rw [Nat.mul_div_cancel_left _ hp.pos] at hm
    have hpm : (p * m).IsRough (p - 1) :=
      (hp.isRough_iff.mpr (by have := hp.pos; omega)).mul hm
    refine ⟨hpm.ne_zero, le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m)) ?_⟩
    have h1 : p * m ≠ 1 := by
      intro h
      exact hp.ne_one (Nat.dvd_one.mp (h ▸ dvd_mul_right p m))
    have h := (rough_iff_lt_minFac hpm.ne_zero h1).mp hpm
    omega
  · rintro ⟨hn, hmin⟩
    have h1 : n ≠ 1 := by
      intro h
      subst n
      exact hp.ne_one (by simpa using hmin.symm)
    have hd : p ∣ n := hmin ▸ Nat.minFac_dvd n
    refine ⟨hd, ((rough_iff_lt_minFac hn h1).mpr (by rw [hmin]; have := hp.pos; omega)).of_dvd
      (Nat.div_dvd_of_dvd hd) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
        hp.pos).ne'⟩

private theorem siftedCount_cons (n : ℕ) (E : Multiset ℕ) (z : ℕ) :
    siftedCount (n ::ₘ E) z = (if n.IsRough z then 1 else 0) + siftedCount E z := by
  by_cases h : n.IsRough z <;> simp [siftedCount, h, Nat.add_comm]

private theorem sieveQuotients_cons_count (n p z : ℕ) (E : Multiset ℕ) (hp : 0 < p) :
    siftedCount (sieveQuotients (n ::ₘ E) p) z =
      (if p ∣ n ∧ (n / p).IsRough z then 1 else 0) + siftedCount (sieveQuotients E p) z := by
  by_cases h : p ∣ n <;> simp [sieveQuotients, hp.ne', siftedCount_cons, h]

private theorem single_count (n w z : ℕ) (hwz : w ≤ z) :
    (if n.IsRough w then 1 else 0 : ℕ) = (if n.IsRough z then 1 else 0) +
      ∑ p ∈ (Finset.Ioc w z).filter Nat.Prime,
        (if p ∣ n ∧ (n / p).IsRough (p - 1) then 1 else 0) := by
  by_cases hn : n = 0
  · subst n
    simp [Nat.isRough_iff]
  by_cases h1 : n = 1
  · subst n
    rw [ite_eq_left (Nat.isRough_one w), ite_eq_left (Nat.isRough_one z)]
    suffices ∑ p ∈ (Finset.Ioc w z).filter Nat.Prime,
        (if p ∣ 1 ∧ (1 / p).IsRough (p - 1) then 1 else 0 : ℕ) = 0 by rw [this, add_zero]
    apply Finset.sum_eq_zero
    intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    simp [hprime.ne_one]
  have hs : ∑ p ∈ (Finset.Ioc w z).filter Nat.Prime,
        (if p ∣ n ∧ (n / p).IsRough (p - 1) then 1 else 0 : ℕ) =
      if w < n.minFac ∧ n.minFac ≤ z then 1 else 0 := by
    let P := (Finset.Ioc w z).filter Nat.Prime
    calc
      _ = ∑ p ∈ P, (if n.minFac = p then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro p hp
        have he : (p ∣ n ∧ (n / p).IsRough (p - 1)) ↔ n.minFac = p :=
          (quotient_rough_iff (Finset.mem_filter.mp hp).2).trans
            ⟨And.right, fun h => ⟨hn, h⟩⟩
        exact ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)
      _ = if w < n.minFac ∧ n.minFac ≤ z then 1 else 0 := by
        simp [P, eq_comm, Nat.minFac_prime h1]
  rw [hs]
  simp only [rough_iff_lt_minFac hn h1]
  split_ifs <;> omega

/-- **Buchstab's identity.** For bounds $w \le z$, the count of positive
members of $E$ with all prime factors greater than $w$ is the corresponding
count at $z$, plus, for each prime $w < p \le z$, the number of positive
quotients of members divisible by $p$ with all prime factors at least $p$.
All counts include multiplicity. This is the inclusive-cutoff version of the
identity in Baker, Harman and Pintz, *The difference between consecutive
primes, II* (2001), §1, p. 533. -/
public theorem siftedCount_eq_add_sum (E : Multiset ℕ) {w z : ℕ} (hwz : w ≤ z) :
    siftedCount E w = siftedCount E z +
      ∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, siftedCount (sieveQuotients E p) (p - 1) := by
  induction E using Multiset.induction_on with
  | empty => simp [siftedCount, sieveQuotients]
  | cons n E ih =>
      rw [siftedCount_cons, siftedCount_cons, single_count n w z hwz, ih]
      have hsum : (∑ p ∈ (Finset.Ioc w z).filter Nat.Prime,
          siftedCount (sieveQuotients (n ::ₘ E) p) (p - 1)) =
          ∑ p ∈ (Finset.Ioc w z).filter Nat.Prime,
            ((if p ∣ n ∧ (n / p).IsRough (p - 1) then 1 else 0) +
              siftedCount (sieveQuotients E p) (p - 1)) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact sieveQuotients_cons_count n p _ E (Finset.mem_filter.mp hp).2.pos
      rw [hsum, Finset.sum_add_distrib]
      ac_rfl

/-- **Primes from a square-cutoff sieve.** Let $z\ge 1$ and suppose that every
member $n$ of $E$ satisfies $z<n<(z+1)^2$. Then the count of members whose
prime divisors all exceed $z$ is the count of prime members, with multiplicity. -/
public theorem siftedCount_eq_card_filter_prime_of_sq_bounds (E : Multiset ℕ) {z : ℕ}
    (hz : 1 ≤ z) (hE : ∀ n ∈ E, z < n ∧ n < (z + 1) ^ 2) :
    siftedCount E z = (E.filter Nat.Prime).card := by
  unfold siftedCount
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro n hn
  obtain ⟨hlo, hhi⟩ := hE n hn
  refine ⟨fun hr => ?_, fun hp => hp.isRough_iff.mpr hlo⟩
  by_contra hnprime
  have h1 : n ≠ 1 := by omega
  have hf := (rough_iff_lt_minFac hr.ne_zero h1).mp hr
  have hsq : (z + 1) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hf) _
  exact hhi.not_ge (hsq.trans (Nat.minFac_sq_le_self hr.pos hnprime))

end Buchstab
end MetaMathlibExt
