/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSum
import MathlibExt.Combinatorics.Enumerative.Partition.CrankGeneratingFunction
import Mathlib.Combinatorics.Enumerative.Partition.GenFun


/-!
# Signed triangular sum of distinct parts with a multiplicity threshold

For a positive threshold, the signed triangular sum of `sumDistinctPartsMultAtLeast`
is a weighted sum of counts of partitions with nonnegative crank. The proof interchanges
finite sums in the weighted partition identity and applies the nonnegative crank identity.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 12 (i).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Signed triangular sum of $s_m$ and nonnegative crank.** Let $m \ge 1$ and $n$ be natural
numbers. Write $s_m(k)$ for the sum of the different parts that appear at least $m$ times in
partitions of $k$, and $C(k)$ for the number of partitions of $k$ with nonnegative crank. Then
$$
\sum_{j \ge 0,\ j(j+1)/2 \le n} (-1)^j s_m\bigl(n - j(j+1)/2\bigr)
= \sum_{j \ge 0,\ mj \le n} j\, C(n - mj).
$$

The paper says $m \ge 0$; the theorem assumes $m \ge 1$, since for $m = 0$ the condition
$mj \le n$ no longer bounds $j$ in the paper's sum. Part (ii) (with $D(k)$, positive crank) is
omitted: it is false for this crank ($m = 1$, $n = 2$: left side $s_1(1) = 1$, right
side $D(1) + 2 D(0) = 0$).

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 12 (i) (`integers-2024-A15-thm-12`). -/
public theorem sumDistinctPartsMultAtLeast_triangular_eq_nonnegCrank (m n : ℕ)
    (hm : 0 < m) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ j * (sumDistinctPartsMultAtLeast m (n - j * (j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j ≤ n),
          (j : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - m * j) =>
              0 ≤ partitionCrank μ).card : ℤ)
    := by
  classical
  let S (k : ℕ) := (Finset.range (k + 1)).filter (fun i => i * (i + 1) / 2 ≤ k)
  let T (k : ℕ) := (Finset.range (k + 1)).filter (fun j => m * j ≤ k)
  let F (i j : ℕ) : ℤ :=
    (-1 : ℤ) ^ i * ((j : ℤ) * (Fintype.card (Nat.Partition
      (n - i * (i + 1) / 2 - m * j)) : ℤ))
  have hC (k : ℕ) :
      ((Finset.univ.filter fun μ : Nat.Partition k => 0 ≤ partitionCrank μ).card : ℤ) =
        ∑ i ∈ S k, (-1 : ℤ) ^ i * (Fintype.card
          (Nat.Partition (k - i * (i + 1) / 2)) : ℤ) := by
    dsimp only [S]
    rw [Finset.sum_filter]
    convert crank_nonneg_partition_count k using 1 <;>
      simp only [partitionCrank, Fintype.card_subtype, Nat.mul_comm]
    congr 1
  change (∑ i ∈ S n, (-1 : ℤ) ^ i *
      (sumDistinctPartsMultAtLeast m (n - i * (i + 1) / 2) : ℤ)) =
    ∑ j ∈ T n, (j : ℤ) *
      ((Finset.univ.filter fun μ : Nat.Partition (n - m * j) =>
        0 ≤ partitionCrank μ).card : ℤ)
  calc
    _ = ∑ i ∈ S n, ∑ j ∈ T (n - i * (i + 1) / 2), F i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sumDistinctPartsMultAtLeast_eq_sum_partition m _ hm]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
      rfl
    _ = ∑ j ∈ T n, ∑ i ∈ S (n - m * j), F i j := by
      apply Finset.sum_comm'
      intro i j
      have hi : i ≤ i * (i + 1) / 2 := by
        apply (Nat.le_div_iff_mul_le (by decide)).2
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp
        · nlinarith
      have hj : j ≤ m * j := Nat.le_mul_of_pos_left j hm
      simp only [S, T, Finset.mem_filter, Finset.mem_range_succ_iff]
      omega
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [F]
      have hsub : n - i * (i + 1) / 2 - m * j =
          n - m * j - i * (i + 1) / 2 := by
        simp only [Nat.sub_sub, Nat.add_comm]
      rw [hsub]
      exact mul_left_comm _ _ _

end

end MetaMathlibExt
