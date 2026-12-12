/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

/-!
# Legendre's identity for partitions into distinct parts

The signed count of partitions of `n` into distinct parts, where a partition is weighted by
`(-1) ^ (number of parts)`, is the coefficient of `X ^ n` in the Euler product
`∏ (1 - X ^ (i + 1))`. Mathlib's pentagonal number theorem for power series identifies this
product with `PowerSeries.pentagonalSeries`, whose coefficients are read off from the generalized
pentagonal numbers. The main result is `MetaMathlibExt.sum_distincts_neg_one_pow_card`.

## References

* Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal of Integer Sequences
  27 (2024), Article 24.6.5, Theorem 1 (Legendre).
-/

namespace MetaMathlibExt

open Finset PowerSeries Nat.Partition
open scoped PowerSeries.WithPiTopology

/- The weight `-1` for a part used exactly once and `0` for any other multiplicity. -/
private def signChar (_i c : ℕ) : ℤ := if c = 1 then -1 else 0

private theorem prod_signChar {n : ℕ} (p : n.Partition) :
    p.parts.toFinsupp.prod signChar = if p.parts.Nodup then (-1) ^ p.parts.card else 0 := by
  rw [Finsupp.prod]
  split_ifs with h
  · rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℤ))]
    · simp [Multiset.toFinset_card_of_nodup h]
    · intro i hi
      have : p.parts.count i = 1 := by
        have := Multiset.nodup_iff_count_le_one.1 h i
        have h2 : 0 < p.parts.count i := by
          simpa [Multiset.count_pos] using hi
        omega
      simp [signChar, this]
  · rw [Multiset.nodup_iff_count_le_one] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (i := i) ?_ ?_
    · simpa [Multiset.count_pos] using (by omega : 0 < p.parts.count i)
    · simp [signChar]
      omega

private theorem coeff_genFun_signChar (n : ℕ) :
    (genFun signChar : ℤ⟦X⟧).coeff n = ∑ p ∈ distincts n, (-1 : ℤ) ^ p.parts.card := by
  rw [coeff_genFun]
  simp_rw [prod_signChar]
  rw [← Finset.sum_filter]
  rfl

private theorem genFun_signChar : (genFun signChar : ℤ⟦X⟧) = pentagonalSeries ℤ := by
  refine (hasProd_genFun signChar).unique ?_
  have hf : (fun i : ℕ => (1 : ℤ⟦X⟧) + ∑' j : ℕ, signChar (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1)))
      = fun i => 1 - X ^ (i + 1) := by
    ext1 i
    rw [tsum_eq_single 0]
    · simp [signChar, sub_eq_add_neg, neg_smul]
    · intro j hj
      simp [signChar, hj]
  have := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  rwa [← hf] at this

private theorem exists_pentagonal_of_two_mul {n j : ℕ}
    (h : 2 * n = j * (3 * j + 1) ∨ 2 * n = j * (3 * j - 1)) :
    ∃ k : ℤ, pentagonal k = n ∧ k.natAbs = j := by
  rcases h with h | h
  · refine ⟨-(j : ℤ), ?_, by simp⟩
    have h2 := two_mul_natCast_pentagonal_neg (j : ℤ)
    have : 2 * (pentagonal (-(j : ℤ)) : ℤ) = 2 * n := by rw [h2]; exact_mod_cast h.symm
    exact_mod_cast (by omega : (pentagonal (-(j : ℤ)) : ℤ) = n)
  · refine ⟨(j : ℤ), ?_, by simp⟩
    have h2 := two_mul_natCast_pentagonal (j : ℤ)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp at h
      simp [pentagonal_def, h]
    · have h3 : 2 * n = j * (3 * j - 1) := h
      have : (j : ℤ) * (3 * j - 1) = ((j * (3 * j - 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ 3 * j)]
        ring
      have : 2 * (pentagonal (j : ℤ) : ℤ) = 2 * n := by
        rw [h2, this, ← h3]; push_cast; ring
      exact_mod_cast (by omega : (pentagonal (j : ℤ) : ℤ) = n)

/-- **Legendre's identity for partitions into distinct parts.** For a natural number $n$, let
$E(n)$ and $O(n)$ be the numbers of partitions of $n$ into distinct parts with an even and an
odd number of parts, respectively. If $2n = j(3j + 1)$ or $2n = j(3j - 1)$ for some integer
$j \ge 0$, then $E(n) - O(n) = (-1)^j$; otherwise $E(n) - O(n) = 0$.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Theorem 1 (Legendre)
(`jis-2024-24.6.5-thm-1`). -/
public theorem sum_distincts_neg_one_pow_card (n : ℕ) :
    (∀ j : ℕ, 2 * n = j * (3 * j + 1) ∨ 2 * n = j * (3 * j - 1) →
        ∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ p.parts.card = (-1) ^ j) ∧
      ((∀ j : ℕ, 2 * n ≠ j * (3 * j + 1) ∧ 2 * n ≠ j * (3 * j - 1)) →
        ∑ p ∈ Nat.Partition.distincts n, (-1 : ℤ) ^ p.parts.card = 0) := by
  rw [← coeff_genFun_signChar, genFun_signChar]
  refine ⟨fun j hj => ?_, fun hj => ?_⟩
  · obtain ⟨k, hk, hkj⟩ := exists_pentagonal_of_two_mul hj
    rw [← hk, coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, hkj]
  · rw [coeff_pentagonalSeries_eq_zero]
    rintro ⟨k, hk⟩
    rcases le_total 0 k with h0 | h0
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      refine (hj j).2 ?_
      have h2 := two_mul_natCast_pentagonal (j : ℤ)
      rw [hk] at h2
      have h1 : 1 ≤ 3 * j ∨ j = 0 := by omega
      rcases h1 with h1 | rfl
      · have : ((2 * n : ℕ) : ℤ) = ((j * (3 * j - 1) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub h1]
          linarith
        exact_mod_cast this
      · simp at h2 ⊢
        omega
    · obtain ⟨j, hjk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0)
      obtain rfl : k = -(j : ℤ) := by omega
      refine (hj j).1 ?_
      have h2 := two_mul_natCast_pentagonal_neg (j : ℤ)
      rw [hk] at h2
      have : ((2 * n : ℕ) : ℤ) = ((j * (3 * j + 1) : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast this

end MetaMathlibExt
