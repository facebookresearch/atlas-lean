/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Signed odd-divisor sum via n-color partitions into odd parts

We prove that the signed odd-divisor sum is the convolution of the signed total
number of parts over n-color partitions into odd parts with the number of
distinct odd n-color partitions.

Below, an odd partition is an n-color partition into odd parts. A pair of an odd partition and one
with distinct parts is the same as their union together with a set of colored parts of that union
(`sum_pairs_eq_sum_powerset`). For a fixed nonempty union, the signed numbers of parts left after
removing each such set add up to zero unless the union consists of copies of a single colored part.
For `m ≥ 1`, there are `sigmaOdd m` unions of that kind of size `m` (`sum_sign_repeated_part`).

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS 25 (2025), Article A94, Corollary 13.
* The pairing with subsets and the powerset cancellation adapt the proof of
  `sigmaOdd_eq_sum_nColor_partsDiff_mul_distinct`, which has no condition on the sizes, from
  `StanleyElderPartsSigmaOddEqSumNColorPartsDiffMulDistinct` in this folder.
-/

namespace MetaMathlibExt

open Finset

/-- The odd partitions of `k`: the `n`-color partitions of `k` in which every part has odd size. -/
private def oddPartitions (k : ℕ) : Finset (Multiset (ℕ × ℕ)) :=
  (nColorPartitions k).filter fun s => ∀ p ∈ s, Odd p.1

private lemma mem_oddPartitions {k : ℕ} {s : Multiset (ℕ × ℕ)} :
    s ∈ oddPartitions k ↔
      (∀ p ∈ s, (1 ≤ p.2 ∧ p.2 ≤ p.1) ∧ Odd p.1) ∧ (s.map Prod.fst).sum = k := by
  simp only [oddPartitions, mem_filter, mem_nColorPartitions, forall_and]
  tauto

/-- For a nonempty finite set `S` of pairs of natural numbers and an integer `c`, the alternating
sum of `c - |T|` over the subsets `T` of `S` is `1` if `S` has one element and `0` otherwise. -/
private lemma sum_powerset_sign_mul_sub_card (S : Finset (ℕ × ℕ)) (hS : S.Nonempty) (c : ℤ) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ #T * (c - #T) = if #S = 1 then 1 else 0 := by
  obtain ⟨a, ha⟩ := hS
  have ha' := notMem_erase a S
  rw [← insert_erase ha, sum_powerset_insert ha', ← sum_add_distrib, card_insert_of_notMem ha']
  trans ∑ T ∈ (S.erase a).powerset, (-1 : ℤ) ^ #T
  · refine sum_congr rfl fun T hT => ?_
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hT) ha')]
    push_cast
    ring
  · simp [sum_powerset_neg_one_pow_card]

/-- Let `g` be an integer weight on multisets with `g 0 = 0`. Summing `g s` over the pairs of an
odd partition `s` of some `1 ≤ k ≤ m` and an odd partition `t` of `m - k` with distinct parts is
the same as summing `g (u - T)` over the odd partitions `u` of `m` and the sets `T` of colored
parts of `u`. The pair `(s, t)` corresponds to `u = t + s` and `T = t`; the terms on the right
that no pair reaches have `u = T` and are zero because `g 0 = 0`. -/
private lemma sum_pairs_eq_sum_powerset (m : ℕ) (g : Multiset (ℕ × ℕ) → ℤ) (hg : g 0 = 0) :
    ∑ k ∈ Icc 1 m, ∑ s ∈ oddPartitions k, ∑ t ∈ oddPartitions (m - k) with t.Nodup, g s =
      ∑ u ∈ oddPartitions m, ∑ T ∈ u.toFinset.powerset, g (u - T.val) := by
  simp only [sum_sigma']
  refine sum_of_injOn (fun x => ⟨x.2.2 + x.2.1, x.2.2.toFinset⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, s, t⟩ hx ⟨l, s', t'⟩ hy h
    simp only [mem_coe, mem_sigma, mem_filter, mem_oddPartitions, Sigma.mk.injEq] at hx hy h
    obtain rfl : t = t' := by
      simpa [hx.2.2.2.dedup, hy.2.2.2.dedup] using congrArg Finset.val (eq_of_heq h.2)
    obtain rfl := add_left_cancel h.1
    rw [← hx.2.1.2, ← hy.2.1.2]
  · rintro ⟨k, s, t⟩ hx
    simp only [mem_coe, mem_sigma, mem_filter, mem_oddPartitions, mem_Icc] at hx ⊢
    obtain ⟨hk, ⟨hs, rfl⟩, ⟨ht, hw⟩, -⟩ := hx
    refine ⟨⟨fun p hp => (Multiset.mem_add.mp hp).elim (ht p) (hs p), ?_⟩, ?_⟩
    · rw [Multiset.map_add, Multiset.sum_add, hw, Nat.sub_add_cancel hk.2]
    · simp [Multiset.toFinset_add]
  · rintro ⟨u, T⟩ hu hnot
    simp only [mem_sigma, mem_oddPartitions, mem_powerset] at hu
    obtain ⟨⟨hu, hw⟩, hT⟩ := hu
    obtain ⟨s, rfl⟩ := Multiset.le_iff_exists_add.mp
      (val_le_iff_val_subset.mpr fun p hp => Multiset.mem_toFinset.mp (hT hp))
    rw [Multiset.map_add, Multiset.sum_add] at hw
    simp only [add_tsub_cancel_left]
    obtain rfl | hs := eq_or_ne s 0
    · exact hg
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hs
    have hp0 := (hu p (Multiset.mem_add.mpr (.inr hp))).2.pos
    have hle := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)
    refine (hnot ⟨⟨(s.map Prod.fst).sum, s, T.val⟩, ?_, by simp⟩).elim
    simp only [mem_coe, mem_sigma, mem_filter, mem_oddPartitions, mem_Icc, and_true]
    exact ⟨by omega, fun p hp => hu p (Multiset.mem_add.mpr (.inr hp)),
      ⟨fun p hp => hu p (Multiset.mem_add.mpr (.inl hp)), by omega⟩, T.nodup⟩
  · rintro ⟨k, s, t⟩ hx
    simp only [mem_sigma, mem_filter] at hx
    simp [hx.2.2.2.dedup]

/-- For `m ≥ 1`, the odd partitions `u` of `m` with a single distinct colored part consist of
`m / d` copies of a part `(d, c)`, where `d` is an odd divisor of `m` and `1 ≤ c ≤ d`. Each has
sign `(-1) ^ (|u| + 1) = (-1) ^ (m + 1)`, so the signs add up to `(-1) ^ (m + 1) * sigmaOdd m`. -/
private lemma sum_sign_repeated_part (m : ℕ) (hm : 1 ≤ m) :
    ∑ u ∈ oddPartitions m with #u.toFinset = 1, (-1 : ℤ) ^ (u.card + 1) =
      (-1) ^ (m + 1) * sigmaOdd m := by
  trans ∑ _x ∈ (m.divisors.filter Odd).sigma (Icc 1), (-1 : ℤ) ^ (m + 1)
  · symm
    refine sum_nbij (fun x => Multiset.replicate (m / x.1) (x.1, x.2)) ?_ ?_ ?_ ?_
    · rintro ⟨d, c⟩ hx
      simp only [mem_sigma, mem_filter, Nat.mem_divisors, mem_Icc] at hx
      obtain ⟨⟨⟨hd, -⟩, hodd⟩, hc⟩ := hx
      rw [mem_filter, mem_oddPartitions]
      refine ⟨⟨fun p hp => ?_, by simp [Nat.div_mul_cancel hd]⟩, ?_⟩
      · obtain rfl := Multiset.eq_of_mem_replicate hp
        exact ⟨hc, hodd⟩
      · simp [Multiset.toFinset_replicate, (Nat.div_pos (Nat.le_of_dvd hm hd) hodd.pos).ne']
    · rintro ⟨d, c⟩ hx ⟨e, b⟩ hy h
      simp only [mem_coe, mem_sigma, mem_filter, Nat.mem_divisors] at hx
      have hq := (Nat.div_pos (Nat.le_of_dvd hm hx.1.1.1) hx.1.2.pos).ne'
      change Multiset.replicate _ (d, c) = Multiset.replicate _ (e, b) at h
      obtain ⟨⟩ := Multiset.eq_of_mem_replicate (h ▸ Multiset.mem_replicate.mpr ⟨hq, rfl⟩)
      rfl
    · intro u hu
      obtain ⟨hu, hcard⟩ := mem_filter.mp hu
      obtain ⟨hu, hw⟩ := mem_oddPartitions.mp hu
      obtain ⟨hn, p, hp⟩ := u.toFinset_card_eq_one_iff.mp hcard
      rw [Multiset.nsmul_singleton] at hp
      obtain ⟨hc, hodd⟩ := hu p (hp ▸ Multiset.mem_replicate.mpr ⟨hn, rfl⟩)
      rw [hp, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul] at hw
      refine ⟨⟨p.1, p.2⟩, ?_, ?_⟩
      · simp [← hw, hc, hodd, hn, hodd.pos.ne']
      · simp only [← hw, Nat.mul_div_cancel _ hodd.pos]
        exact hp.symm
    · rintro ⟨d, c⟩ hx
      simp only [mem_sigma, mem_filter, Nat.mem_divisors] at hx
      nth_rw 1 [Multiset.card_replicate, ← Nat.div_mul_cancel hx.1.1.1]
      rw [pow_succ, pow_mul', hx.1.2.neg_one_pow, pow_succ]
  · simp [sigmaOdd, mul_comm]

/-- **Signed odd-divisor sum via $n$-color partitions into odd parts.** For $r \ge 0$ let
$U_o(r)$ (resp. $U_e(r)$) be the total number of parts, counted with multiplicity, over the
$n$-color partitions of $r$ in which every part has odd size and the number of parts is odd
(resp. even), and let $C(O, D, r)$ be the number of $n$-color partitions of $r$ into distinct
colored parts all of odd size. Then for every $m \ge 1$,
$$(-1)^{m+1} \sigma_{\mathrm{odd}}(m) =
\sum_{k=1}^{m} \bigl(U_o(k) - U_e(k)\bigr)\, C(O, D, m-k),$$
where $\sigma_{\mathrm{odd}}(m)$ is the sum of the odd divisors of $m$.

The subscripts of $U_o$ and $U_e$ give the parity of the number of parts. With the printed
(swapped) definition of $U_o$ and $U_e$ the identity fails at $m = 1$: the left side is $1$
and the right side is $(0 - 1) \cdot 1 = -1$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Corollary 13 (`integers-2025-A94-cor-13`). -/
public theorem neg_one_pow_mul_sigmaOdd_eq_sum_nColor_oddPartsDiff (m : ℕ) (hm : 1 ≤ m) :
    (-1 : ℤ) ^ (m + 1) * sigmaOdd m =
      ∑ k ∈ Finset.Icc 1 m,
        (((∑ s ∈ (nColorPartitions k).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card :
              ℕ) : ℤ) -
            ((∑ s ∈ (nColorPartitions k).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
              s.card : ℕ) : ℤ)) *
          ((nColorPartitions (m - k)).filter fun s => s.Nodup ∧ ∀ p ∈ s, Odd p.1).card := by
  calc
    _ = ∑ u ∈ oddPartitions m with #u.toFinset = 1, (-1 : ℤ) ^ (u.card + 1) :=
      (sum_sign_repeated_part m hm).symm
    _ = ∑ u ∈ oddPartitions m, ∑ T ∈ u.toFinset.powerset,
          (-1 : ℤ) ^ ((u - T.val).card + 1) * (u - T.val).card := by
      rw [sum_filter]
      refine sum_congr rfl fun u hu => ?_
      have hne : u.toFinset.Nonempty := by
        rw [Multiset.toFinset_nonempty]
        rintro rfl
        have hw := (mem_oddPartitions.mp hu).2
        rw [Multiset.map_zero, Multiset.sum_zero] at hw
        omega
      rw [← mul_boole, ← sum_powerset_sign_mul_sub_card _ hne u.card, mul_sum]
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨s, rfl⟩ := Multiset.le_iff_exists_add.mp (val_le_iff_val_subset.mpr fun p hp =>
        Multiset.mem_toFinset.mp (mem_powerset.mp hT hp))
      have hsq : (-1 : ℤ) ^ #T * (-1) ^ #T = 1 := by simp [← mul_pow]
      rw [add_tsub_cancel_left, Multiset.card_add, card_val]
      push_cast
      linear_combination -(-1 : ℤ) ^ s.card * s.card * hsq
    _ = ∑ k ∈ Icc 1 m, ∑ s ∈ oddPartitions k, ∑ t ∈ oddPartitions (m - k) with t.Nodup,
          (-1 : ℤ) ^ (s.card + 1) * s.card :=
      (sum_pairs_eq_sum_powerset m (fun s => (-1) ^ (s.card + 1) * s.card) (by simp)).symm
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      simp only [sum_const, nsmul_eq_mul, ← mul_sum]
      rw [mul_comm]
      congr 1
      · simp only [← filter_filter, Nat.cast_sum]
        rw [sum_filter (fun s => Odd (Multiset.card s)),
          sum_filter (fun s => Even (Multiset.card s)), ← sum_sub_distrib]
        refine sum_congr rfl fun s _ => ?_
        obtain h | h := s.card.even_or_odd
        · simp [h, Nat.not_odd_iff_even.mpr h, h.add_one.neg_one_pow]
        · simp [h, Nat.not_even_iff_odd.mpr h, h.add_one.neg_one_pow]
      · simp only [oddPartitions, filter_filter, and_comm]

end MetaMathlibExt
