/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.MercaDistinctPartsSum
import MathlibExt.Combinatorics.Enumerative.Partition.CrankGeneratingFunction

/-!
# Different parts in a residue class and partitions of nonnegative crank

For natural numbers `m`, `r`, `n` with `r < m`, the signed triangular sum of the
residue-class distinct-part sums `a_{r,m}` equals the residue-weighted count of partitions
with nonnegative crank. The proof expands `a_{r,m}` by
`sumDistinctPartsModEq_eq_sum_partition`, expands the crank counts by
`crank_nonneg_partition_count`, and exchanges the two finite sums.

## References

* Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
  Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
  Article A15, Theorem 11 (i).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Different parts in a residue class and partitions of nonnegative crank.** Let $m$, $r$ and
$n$ be natural numbers with $r < m$, and for $k \ge 0$ let $a_{r,m}(k)$ be the sum, over all
partitions of $k$, of the different parts congruent to $r$ modulo $m$, each counted once per
partition whatever its multiplicity. Let $C(k)$ be the number of partitions of $k$ whose crank is
nonnegative. Then
$$\sum_{j \ge 0,\ j(j+1)/2 \le n} (-1)^j a_{r,m}(n - j(j+1)/2)
= \sum_{j \ge 0,\ mj + r \le n} (mj + r)\, C(n - mj - r).$$

The companion identity of the source with the number $D(k)$ of partitions of $k$ with positive
crank is not stated: it fails for this crank, since $D(1) = 0$ while $p(1) - C(1) = 1$, where
$p(k)$ is the number of partitions of $k$ (for $m = 2$, $r = 1$, $n = 2$ its left side is $1$ and
its right side is $0$).

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 11 (i) (`integers-2024-A15-thm-11`). -/
public theorem sumDistinctPartsModEq_triangular_eq_nonnegCrank (m r n : ℕ)
    (hrm : r < m) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ j * (sumDistinctPartsModEq m r (n - j * (j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j + r ≤ n),
          ((m * j + r : ℕ) : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - (m * j + r)) =>
              0 ≤ partitionCrank μ).card : ℤ) := by
  let b (i : ℕ) : ℕ := i * (i + 1) / 2
  let a (j : ℕ) : ℕ := m * j + r
  let S (k : ℕ) := (Finset.range (k + 1)).filter (fun i => b i ≤ k)
  let T (k : ℕ) := (Finset.range (k + 1)).filter (fun j => a j ≤ k)
  let P (k : ℕ) : ℤ := (Fintype.card (Nat.Partition k) : ℤ)
  let C (k : ℕ) : ℤ :=
    ((Finset.univ.filter fun μ : Nat.Partition k => 0 ≤ partitionCrank μ).card : ℤ)
  let sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i
  let F (i j : ℕ) : ℤ := sgn i * ((a j : ℤ) * P (n - b i - a j))
  have hC (k : ℕ) : C k = ∑ i ∈ S k, sgn i * P (k - b i) := by
    have h := crank_nonneg_partition_count k
    have hfilt : (Finset.univ.filter fun μ : Nat.Partition k => 0 ≤ partitionCrank μ)
        = Finset.univ.filter fun P : Nat.Partition k => 0 ≤ (if Multiset.count 1 P.parts = 0
          then (P.parts.sup : ℤ)
          else (((P.parts.filter (fun i => Multiset.count 1 P.parts < i)).card : ℤ)
            - (Multiset.count 1 P.parts : ℤ))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [partitionCrank]
    have hcard : C k = Fintype.card { P : Nat.Partition k // 0 ≤ (if Multiset.count 1 P.parts
        = 0 then (P.parts.sup : ℤ) else (((P.parts.filter
        (fun i => Multiset.count 1 P.parts < i)).card : ℤ)
        - (Multiset.count 1 P.parts : ℤ)))} := by
      simp only [C, hfilt]
      congr 1
      rw [Fintype.card_subtype]
    rw [hcard, h]
    simp only [S, sgn, P, b]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.mul_comm (i + 1) i]
  have hA (k : ℕ) : (sumDistinctPartsModEq m r k : ℤ) =
      ∑ j ∈ T k, (a j : ℤ) * P (k - a j) := by
    rw [sumDistinctPartsModEq_eq_sum_partition m r k hrm]
    simp only [T, a, P, Nat.cast_sum, Nat.cast_mul]
  have hb (i : ℕ) : i ≤ b i := by
    simp only [b]
    cases i with
    | zero => exact Nat.zero_le _
    | succ t =>
        have hexp : (t + 1) * ((t + 1) + 1) = (t + 1) * (t + 1) + (t + 1) := by
          rw [mul_add, mul_one]
        have hsq : t + 1 ≤ (t + 1) * (t + 1) := by
          have hexp2 : (t + 1) * (t + 1) = (t + 1) * t + (t + 1) := by
            rw [mul_add, mul_one]
          have hnn : 0 ≤ (t + 1) * t := Nat.zero_le _
          omega
        omega
  have ha (j : ℕ) : j ≤ a j := by
    have hj : j ≤ m * j := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right j (show 1 ≤ m by omega)
    exact hj.trans (Nat.le_add_right _ _)
  change (∑ i ∈ S n, sgn i * (sumDistinctPartsModEq m r (n - b i) : ℤ)) =
    ∑ j ∈ T n, (a j : ℤ) * C (n - a j)
  calc
    _ = ∑ i ∈ S n, ∑ j ∈ T (n - b i), F i j := by
      simp only [hA, Finset.mul_sum, F]
    _ = ∑ j ∈ T n, ∑ i ∈ S (n - a j), F i j := by
      refine Finset.sum_comm' (s := S n) (t := fun i => T (n - b i))
        (t' := T n) (s' := fun j => S (n - a j)) (f := F) ?_
      intro i j
      have hi := hb i
      have hj := ha j
      simp only [S, T, Finset.mem_filter, Finset.mem_range_succ_iff]
      constructor
      · rintro ⟨⟨hi_le, hbi⟩, hj_le, haj⟩
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · rintro ⟨⟨hj_le, haj⟩, hi_le, hbi⟩
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hC (n - a j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : n - b i - a j = n - a j - b i := by
        simp only [Nat.sub_sub, Nat.add_comm]
      dsimp only [F]
      rw [hsub]
      exact mul_left_comm _ _ _

end

end MetaMathlibExt
