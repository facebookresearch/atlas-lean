/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.ShiftSieve
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # Distinct factors of positive sifted differences -/

namespace MathlibExt.NumberTheory.Romanoff

open Finset Brun

/-- **Few distinct factors after removing the middle primes.** Suppose $m<N\le Z^r$ survives
sifting at shift $a\le m$ for $y<p\le Z=2^{2^J}$. Then $m-a$ has at most $\pi(y)+r$ distinct
prime divisors, counting zero as having no prime factors. -/
public theorem primeFactors_sub_le {N y J a m r : ℕ} (hm : m ∈ sift N y J a) (ha : a ≤ m)
    (hN : N ≤ cutoff J ^ r) : (m - a).primeFactors.card ≤ (Nat.primesLE y).card + r := by
  obtain ⟨hmlt, havoid⟩ := mem_filter.mp hm
  let n := m - a
  by_cases hn : n = 0
  · change n.primeFactors.card ≤ _; simp [hn]
  let s := n.primeFactors.filter (y < ·)
  have hs (p) (hp : p ∈ s) : cutoff J < p := by
    obtain ⟨hpn, hyp⟩ := mem_filter.mp hp
    by_contra! hle
    have hq : p ∈ sievePrimes y J := mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primeFactors hpn⟩, hyp⟩
    exact havoid p hq ((Nat.modEq_iff_dvd' ha).mpr (Nat.dvd_of_mem_primeFactors hpn)).symm
  have hl : s.card ≤ r := by
    apply (Nat.pow_le_pow_iff_right (by exact Nat.le_self_pow (by positivity) 2 : 1 < cutoff J)).mp
    calc
      _ = ∏ _p ∈ s, cutoff J := (prod_const _).symm
      _ ≤ ∏ p ∈ s, p := prod_le_prod fun p hp ↦ (hs p hp).le
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        ((prod_dvd_prod_of_subset s n.primeFactors id (filter_subset ..)).trans
          (Nat.prod_primeFactors_dvd n))
      _ ≤ cutoff J ^ r := ((Nat.sub_le ..).trans (mem_range.mp hmlt).le).trans hN
  have hsmall : n.primeFactors.filter (fun p ↦ ¬ y < p) ⊆ Nat.primesLE y := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨le_of_not_gt (mem_filter.mp hp).2,
      Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have h := card_filter_add_card_filter_not (s := n.primeFactors) (p := (y < ·))
  change n.primeFactors.card ≤ _
  rw [← h, add_comm]
  exact Nat.add_le_add (card_le_card hsmall) hl

/-- **Representations from the sifted union.** If $N\le Z^r$, all except at most $2^L$ members
of the union of the survivors at shifts $2^i$, $0\le i<L$, are sums of a power of two and a
natural number with at most $\pi(y)+r$ distinct prime divisors, counting zero as having none. -/
public theorem union_card_le_almost_count (N y J L r : ℕ) (hN : N ≤ cutoff J ^ r) :
    let P (m : ℕ) := ∃ k n : ℕ, m = 2 ^ k + n ∧ n.primeFactors.card ≤ (Nat.primesLE y).card + r
    open Classical in
    ((range L).biUnion (fun i ↦ sift N y J (2 ^ i))).card ≤ ((range N).filter P).card + 2 ^ L := by
  classical
  dsimp only
  let A := (range L).biUnion (fun i ↦ sift N y J (2 ^ i))
  let P (m : ℕ) := ∃ k n : ℕ, m = 2 ^ k + n ∧ n.primeFactors.card ≤ (Nat.primesLE y).card + r
  have hsub : A ⊆ (range N).filter P ∪ range (2 ^ L) := by
    intro m hm
    obtain ⟨i, hi, hmi⟩ := mem_biUnion.mp hm
    by_cases h : m < 2 ^ L
    · exact mem_union_right _ (mem_range.mpr h)
    · have hi' : 2 ^ i ≤ m :=
        (Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le).trans (le_of_not_gt h)
      exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hmi).1, i, m - 2 ^ i,
        (Nat.add_sub_of_le hi').symm, primeFactors_sub_le hmi hi' hN⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans_eq (by rw [card_range]))

end MathlibExt.NumberTheory.Romanoff
