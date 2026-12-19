/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Sieve.Buchstab

/-!
# The two-step Buchstab decomposition on a short interval

We keep the square-root restriction on the second prime exactly, not just up
to an endpoint error. Counts are combined by addition to avoid natural-number
subtraction.
-/

namespace MetaMathlibExt.Buchstab

open Finset

/-- **Successive sieve quotients.** For positive integers $p,q$ and a finite
multiset $E$ of natural numbers, dividing the multiples of $p$ by $p$ and then
the multiples of $q$ by $q$ gives the quotients by $pq$, with multiplicity. -/
public theorem sieveQuotients_mul (E : Multiset ℕ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    sieveQuotients (sieveQuotients E p) q = sieveQuotients E (p * q) := by
  simp only [sieveQuotients, hp.ne', hq.ne', (Nat.mul_pos hp hq).ne', ite_false,
    Multiset.filter_map, Multiset.filter_filter, Multiset.map_map]
  refine Multiset.map_congr (Multiset.filter_congr ?_) ?_
  · intro n _
    change (q ∣ n / p ∧ p ∣ n) ↔ p * q ∣ n
    refine ⟨fun h => (Nat.dvd_div_iff_mul_dvd h.2).mp h.1, fun h => ?_⟩
    have hd := (dvd_mul_right p q).trans h
    exact ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr h, hd⟩
  · exact fun n _ => Nat.div_div_eq_div_mul n p q

private theorem second_prime_bound {E : Multiset ℕ} {z X p q : ℕ}
    (hE : ∀ n ∈ E, z ^ 2 < n ∧ n < X) (hp : p ≤ z) (hq : q < p)
    (hne : siftedCount (sieveQuotients E (p * q)) (q - 1) ≠ 0) : p * q ^ 2 < X := by
  have hex : ∃ m ∈ sieveQuotients E (p * q), m.IsRough (q - 1) := by
    by_contra! h
    exact hne (by unfold siftedCount; rw [Multiset.filter_eq_nil.mpr h]; rfl)
  obtain ⟨m, hm, hr⟩ := hex
  unfold sieveQuotients at hm
  split at hm
  · simp at hm
  obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hm
  obtain ⟨hen, hd⟩ := Multiset.mem_filter.mp hn
  obtain ⟨hl, hu⟩ := hE n hen
  have he : p * q * (n / (p * q)) = n := Nat.mul_div_cancel' hd
  have h1 : n / (p * q) ≠ 1 := by
    intro h
    rw [h, mul_one] at he
    have hle := Nat.mul_le_mul hp (hq.le.trans hp)
    rw [sq] at hl
    omega
  have hf := hr.lt_of_prime_dvd (Nat.minFac_prime h1) (Nat.minFac_dvd _)
  have hf' := Nat.minFac_le (Nat.pos_of_ne_zero hr.ne_zero)
  have hq' : q ≤ n / (p * q) := by omega
  rw [sq, ← mul_assoc]
  exact (Nat.mul_le_mul_left _ hq').trans_lt (he.trans_lt hu)

/-- **Two-step decomposition of the prime count.** Let $z\ge1$ and let every
member $n$ of a finite multiset $E$ satisfy $z^2<n<X\le(z+1)^2$. Write $E_d$
for the multiset of quotients by $d$ and $S(E,u)$ for the number of elements of $E$
with all prime divisors greater than $u$. Given $w\le z$ and $v(p)<p$ for each
prime $w<p\le z$, the prime count plus $\sum_p S(E_p,v(p))$ equals $S(E,w)$ plus
$\sum_{p,q} S(E_{pq},q-1)$, where $p$ ranges over those primes and $q$ over
primes $v(p)<q<p$ satisfying $pq^2<X$. Repeated elements count separately.

This is the inclusive-cutoff version of the identity in Baker, Harman and Pintz,
*The difference between consecutive primes, II* (2001), §1, equation (1.2), p. 533. -/
public theorem two_step_prime_count (E : Multiset ℕ) {w z X : ℕ} (v : ℕ → ℕ)
    (hz : 1 ≤ z) (hX : X ≤ (z + 1) ^ 2) (hE : ∀ n ∈ E, z ^ 2 < n ∧ n < X)
    (hw : w ≤ z) (hv : ∀ p ∈ (Ioc w z).filter Nat.Prime, v p < p) :
    (E.filter Nat.Prime).card +
        (∑ p ∈ (Ioc w z).filter Nat.Prime, siftedCount (sieveQuotients E p) (v p)) =
      siftedCount E w + ∑ p ∈ (Ioc w z).filter Nat.Prime,
        ∑ q ∈ ((Ioc (v p) (p - 1)).filter Nat.Prime).filter (fun q => p * q ^ 2 < X),
          siftedCount (sieveQuotients E (p * q)) (q - 1) := by
  have hE' : ∀ n ∈ E, z < n ∧ n < (z + 1) ^ 2 := by
    intro n hn
    have hzz : z ≤ z ^ 2 := by
      simpa [sq] using Nat.mul_le_mul_left z hz
    exact ⟨hzz.trans_lt (hE n hn).1, (hE n hn).2.trans_le hX⟩
  rw [siftedCount_eq_add_sum E hw, siftedCount_eq_card_filter_prime_of_sq_bounds E hz hE',
    add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp₀ := (mem_filter.mp hp).2.pos
  have hzp := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hvp := hv p hp
  rw [siftedCount_eq_add_sum (sieveQuotients E p) (show v p ≤ p - 1 by omega)]
  congr 1
  rw [Finset.sum_filter_of_ne (p := fun q => p * q ^ 2 < X)]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [sieveQuotients_mul E hp₀ (mem_filter.mp hq).2.pos]
  · intro q hq hne
    have hqp := (mem_Ioc.mp (mem_filter.mp hq).1).2
    exact second_prime_bound hE hzp (by omega) hne

/-- **Lower bound after truncating the second Buchstab sum.** Let $z\ge1$ and suppose
every member $n$ of a finite multiset $E$ satisfies $z<n<X\le(z+1)^2$. Let $w\le z$ and
$v(p)<p$ for each prime $w<p\le z$. Write $E_d$ for the multiset of quotients by $d$ and
$S(E,u)$ for the count of members of $E$ with every prime factor greater than $u$.
Then $S(E,w)+\sum_{p,q} S(E_{pq},q-1)$ is at most the number of primes in $E$ plus
$\sum_p S(E_p,v(p))$. Here $p$ runs over the indicated primes and $q$ over primes
$v(p)<q<p$ satisfying $pq^2<X$. All counts include multiplicity. -/
public theorem truncated_two_step_le (E : Multiset ℕ) {w z X : ℕ} (v : ℕ → ℕ)
    (hz : 1 ≤ z) (hX : X ≤ (z + 1) ^ 2) (hE : ∀ n ∈ E, z < n ∧ n < X)
    (hw : w ≤ z) (hv : ∀ p ∈ (Ioc w z).filter Nat.Prime, v p < p) :
    siftedCount E w + (∑ p ∈ (Ioc w z).filter Nat.Prime,
        ∑ q ∈ ((Ioc (v p) (p - 1)).filter Nat.Prime).filter (fun q => p * q ^ 2 < X),
          siftedCount (sieveQuotients E (p * q)) (q - 1)) ≤
      (E.filter Nat.Prime).card +
        ∑ p ∈ (Ioc w z).filter Nat.Prime, siftedCount (sieveQuotients E p) (v p) := by
  have hE' : ∀ n ∈ E, z < n ∧ n < (z + 1) ^ 2 := fun n hn =>
    ⟨(hE n hn).1, (hE n hn).2.trans_le hX⟩
  rw [siftedCount_eq_add_sum E hw, siftedCount_eq_card_filter_prime_of_sq_bounds E hz hE',
    add_assoc, ← Finset.sum_add_distrib]
  apply Nat.add_le_add_left
  refine Finset.sum_le_sum fun p hp => ?_
  have hp₀ := (mem_filter.mp hp).2.pos
  have hvp := hv p hp
  rw [siftedCount_eq_add_sum (sieveQuotients E p) (show v p ≤ p - 1 by omega)]
  apply Nat.add_le_add_left
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _))
  apply Finset.sum_le_sum
  intro q hq
  rw [sieveQuotients_mul E hp₀ (mem_filter.mp hq).2.pos]

end MetaMathlibExt.Buchstab
