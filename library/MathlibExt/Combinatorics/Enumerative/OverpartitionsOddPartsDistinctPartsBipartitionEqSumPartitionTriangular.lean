/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.PentagonalNumber
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

/-!
# Bipartitions into distinct parts from the partition function

Gauss's triangular series identity and Euler products show that the square of the distinct-part
generating function equals the partition generating function times the triangular theta series.
Coefficient extraction gives the finite triangular sum, including degree zero.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 12 (`integers-2026-A60-thm-12`).
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

/-- **Bipartitions into distinct parts.** Let $\operatorname{pd}(m)$ be the number of partitions
of $m$ into distinct parts. For a natural number $n$, $q(n)$ is the number of ordered pairs of
partitions into distinct parts whose sizes add up to $n$, that is,
$q(n) = \sum_{k=0}^{n} \operatorname{pd}(k) \operatorname{pd}(n-k)$.

Its generating function is $\sum_{n \ge 0} q(n) x^n = (-x; x)_\infty^2$, where
$(a; x)_\infty = \prod_{i \ge 0} (1 - a x^i)$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Section 3 (definition of `q(n)` before Theorem 12). -/
public def distinctPartsBipartitionCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.Partition.distincts k).card * (Nat.Partition.distincts (n - k)).card

namespace distinctPartsBipartitionAux

open PowerSeries
open scoped PowerSeries.WithPiTopology

private noncomputable abbrev distinctSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => ((Nat.Partition.distincts n).card : ℤ)

private noncomputable abbrev partitions : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (partitionFunction n : ℤ)

private theorem expanded_euler_hasProd (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun j : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (j + 1)))
      (expand k hk (pentagonalSeries ℤ)) := by
  have hc : Continuous (expand k hk (R := ℤ)) := by
    rw [continuous_iff_continuousAt]
    intro F
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    by_cases hd : k ∣ n
    · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto F
    · simp [coeff_expand, hd]
  simpa only [Function.comp_def, map_sub, map_one, map_pow, expand_X, ← pow_mul] using
    (WithPiTopology.hasProd_one_sub_X_pow ℤ).map (expand k hk) hc

private theorem distinct_mul_euler :
    distinctSeries * pentagonalSeries ℤ = expand 2 two_ne_zero (pentagonalSeries ℤ) := by
  have hd : HasProd (fun i => (1 : ℤ⟦X⟧) + X ^ (i + 1)) distinctSeries := by
    simpa only [Nat.Partition.countRestricted_two, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.mul_zero, Nat.mul_one, pow_zero] using
      (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide))
  have he := WithPiTopology.hasProd_one_sub_X_pow ℤ
  have hp : HasProd (fun i => (1 : ℤ⟦X⟧) - X ^ (2 * (i + 1)))
      (distinctSeries * pentagonalSeries ℤ) :=
    (hd.mul he).congr_fun fun i => by rw [mul_comm 2, pow_mul]; ring
  have htwo' := expanded_euler_hasProd 2 two_ne_zero
  exact hp.unique htwo'

private theorem series_identity : distinctSeries ^ 2 = partitions * triangularThetaSeries := by
  have he : pentagonalSeries ℤ ≠ 0 := by
    intro h
    have hc := congrArg (coeff (pentagonal 0)) h
    simp at hc
  apply mul_right_cancel₀ (pow_ne_zero 2 he)
  calc
    distinctSeries ^ 2 * pentagonalSeries ℤ ^ 2 =
        (distinctSeries * pentagonalSeries ℤ) ^ 2 := (mul_pow _ _ _).symm
    _ = expand 2 two_ne_zero (pentagonalSeries ℤ) ^ 2 := by rw [distinct_mul_euler]
    _ = (partitions * pentagonalSeries ℤ) * (triangularThetaSeries * pentagonalSeries ℤ) := by
      rw [triangularThetaSeries_mul_pentagonal, mk_partitionFunction_mul_pentagonalSeries, one_mul]
    _ = partitions * triangularThetaSeries * pentagonalSeries ℤ ^ 2 := by ring

private theorem triangle_le (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  by_cases hk : k = 0
  · simp [hk]
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have hkpos : 1 ≤ k := by omega
    nlinarith

private theorem triangle_injective : Function.Injective (fun k : ℕ => k * (k + 1) / 2) := by
  intro a b h
  have ha : 2 * (a * (a + 1) / 2) = a * (a + 1) := by
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
  have hb : 2 * (b * (b + 1) / 2) = b * (b + 1) := by
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self b).two_dvd
  have he := congrArg (2 * ·) h
  rw [ha, hb] at he
  nlinarith

private theorem coeff_partition_triangular (n : ℕ) :
    (partitions * triangularThetaSeries).coeff n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        (Fintype.card (Nat.Partition (n - k * (k + 1) / 2)) : ℤ) := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let s := (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n)
  let degrees := s.image (fun k => k * (k + 1) / 2)
  have hsub : degrees ⊆ Finset.range (n + 1) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
  have hvan : ∀ i ∈ Finset.range (n + 1), i ∉ degrees →
      triangularThetaSeries.coeff i * partitions.coeff (n - i) = 0 := by
    intro i hi hmiss
    have hnot : i ∉ (Finset.range (i + 1)).image (fun k => k * (k + 1) / 2) := by
      intro hm
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hm
      apply hmiss
      apply Finset.mem_image.mpr
      refine ⟨k, Finset.mem_filter.mpr ⟨?_, ?_⟩, he⟩
      · have hk := Finset.mem_range.mp hk
        have hi := Finset.mem_range.mp hi
        exact Finset.mem_range.mpr (by omega)
      · have hi := Finset.mem_range.mp hi
        omega
    rw [coeff_triangularThetaSeries, ite_eq_right hnot, zero_mul]
  rw [← Finset.sum_subset hsub hvan, Finset.sum_image
    (fun _ _ _ _ h => triangle_injective h)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hmem : k * (k + 1) / 2 ∈
      (Finset.range (k * (k + 1) / 2 + 1)).image (fun j => j * (j + 1) / 2) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (triangle_le k)), rfl⟩
  rw [coeff_triangularThetaSeries, ite_eq_left hmem, one_mul, partitions, coeff_mk]
  rfl

end distinctPartsBipartitionAux

open distinctPartsBipartitionAux in
/-- **Bipartitions into distinct parts from the partition function.** Let $q(n)$ be the number of
ordered pairs of partitions into distinct parts whose sizes add up to $n$, and let $p(m)$ be the
number of partitions of $m$. For every $n \ge 0$, $q(n) = \sum_{k \ge 0} p(n - k(k+1)/2)$, where
the sum runs over the $k$ with $k(k+1)/2 \le n$.

The source states this for $n > 0$; it also holds at $n = 0$, where both sides equal $1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 12 (`integers-2026-A60-thm-12`). -/
public theorem distinctPartsBipartition_eq_sum_partition_triangular (n : ℕ) :
    distinctPartsBipartitionCount n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        Fintype.card (Nat.Partition (n - k * (k + 1) / 2))
    := by
  apply Nat.cast_injective (R := ℤ)
  have h := congrArg (coeff n) series_identity
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_partition_triangular] at h
  simpa only [distinctSeries, coeff_mk, distinctPartsBipartitionCount,
    Nat.cast_sum, Nat.cast_mul] using h

end

end MetaMathlibExt
