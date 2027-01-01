/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.Lemmas

@[expose] public section

open scoped BigOperators
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

/-- **The partition function.** For a natural number $n$, $p(n)$ is the number of partitions of
$n$, that is, of ways of writing $n$ as a sum of positive integers, disregarding order.

Source: https://en.wikipedia.org/wiki/Pentagonal_number_theorem
("Pentagonal number theorem", statement `pentagonal-s1`). -/
def partitionFunction (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/-- **The partition number of zero.** Let $p(n)$ be the number of partitions of $n$. Then
$p(0) = 1$: the only partition of $0$ is the empty one. -/
@[simp]
theorem partitionFunction_zero : partitionFunction 0 = 1 :=
  Fintype.card_unique

/-- **The partition number of one.** Let $p(n)$ be the number of partitions of $n$. Then
$p(1) = 1$: the only partition of $1$ is $1$ itself. -/
@[simp]
theorem partitionFunction_one : partitionFunction 1 = 1 :=
  Fintype.card_unique

private theorem genFun_one_coeff (n : ℕ) :
    (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff n = ((partitionFunction n : ℕ) : ℤ) := by
  rw [Nat.Partition.coeff_genFun]
  simp only [Finsupp.prod_fun_one]
  unfold partitionFunction
  rw [Finset.sum_const, Finset.card_univ]
  simp

/-- **Partition generating function with unit weights.** Let $p(n)$ be the number of partitions
of $n$. Over the integers, $\sum_{n \ge 0} p(n)\, x^n$ equals the weighted partition generating
function $\sum_{n \ge 0} \sum_{\lambda} \prod_{i} f(i, c_i(\lambda))\, x^n$ with all weights
$f(i, c) = 1$, where $\lambda$ runs over the partitions of $n$, $i$ over the distinct parts of
$\lambda$, and $c_i(\lambda)$ is the number of times $i$ occurs in $\lambda$. -/
theorem mk_partitionFunction_eq_genFun :
    PowerSeries.mk (fun n => ((partitionFunction n : ℕ) : ℤ))
      = Nat.Partition.genFun (fun _ _ => (1 : ℤ)) := by
  ext n
  rw [genFun_one_coeff]
  simp

private theorem factor_rewrite (i : ℕ) :
    (1 : PowerSeries ℤ) +
        ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)) =
      ∑' j : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) := by
  have hs : Summable (fun j : ℕ => (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j)) := by
    have h : Summable (fun j : ℕ => ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) ^ j) := by
      apply PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
      simp
    simpa [pow_mul] using h
  have h2 := hs.tsum_eq_zero_add
  simp only [Nat.mul_zero, pow_zero] at h2
  rw [h2]
  congr 1
  apply tsum_congr
  intro j
  rw [one_smul]

private theorem factor_mul (i : ℕ) :
    (∑' j : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j)) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) = 1 := by
  have h : (∑' j : ℕ, ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) ^ j) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) = 1 := by
    apply PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    simp
  simpa [pow_mul] using h

/-- **Euler's identity for the partition generating function.** Let $p(n)$ be the number of
partitions of $n$. Over the integers,
$\left(\sum_{n \ge 0} p(n)\, x^n\right) \cdot \sum_{k \in \mathbb{Z}} (-1)^k x^{k(3k-1)/2} = 1$.
By the pentagonal number theorem the second factor equals $\prod_{i \ge 1} (1 - x^i)$. -/
theorem mk_partitionFunction_mul_pentagonalSeries :
    PowerSeries.mk (fun n => ((partitionFunction n : ℕ) : ℤ)) *
      PowerSeries.pentagonalSeries ℤ = 1 := by
  have hP : PowerSeries.mk (fun n => ((partitionFunction n : ℕ) : ℤ)) =
      ∏' i : ℕ, ((1 : PowerSeries ℤ) +
        ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) := by
    rw [mk_partitionFunction_eq_genFun]
    exact Nat.Partition.genFun_eq_tprod (fun _ _ => (1 : ℤ))
  have hS : PowerSeries.pentagonalSeries ℤ =
      ∏' i : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) :=
    (PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ).symm
  have hmult1 : Multipliable (fun i : ℕ => ((1 : PowerSeries ℤ) +
      ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))) :=
    (Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))).multipliable
  have hmult2 : Multipliable (fun i : ℕ => (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) :=
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ).multipliable
  have hterm : ∀ i : ℕ, ((1 : PowerSeries ℤ) +
      ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) = 1 := by
    intro i
    rw [factor_rewrite, factor_mul]
  have h1 : (∏' i : ℕ, ((1 : PowerSeries ℤ) +
      ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) = 1 := by
    rw [tprod_congr hterm, tprod_one]
  have hprod : (∏' i : ℕ, ((1 : PowerSeries ℤ) +
      ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) =
      (∏' i : ℕ, ((1 : PowerSeries ℤ) +
        ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))) *
      (∏' i : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) :=
    Multipliable.tprod_mul hmult1 hmult2
  rw [hP, hS, ← hprod, h1]

/-- **Euler's pentagonal recurrence for the partition function.** Let $p(n)$ be the number of
partitions of $n$, and for an integer $k$ let $g(k) = k(3k - 1)/2$ be the generalized pentagonal
number of $k$. For every natural number $n \ge 1$,
$p(n) = \sum_{k} (-1)^{k+1}\, p(n - g(k))$, where the sum runs over the nonzero integers $k$
with $g(k) \le n$.

Proves `Wanted` entry `pentagonal_number_theorem`.

Source: https://en.wikipedia.org/wiki/Pentagonal_number_theorem
("Pentagonal number theorem", statement `pentagonal-s1`). -/
theorem pentagonal_number_theorem (n : ℕ) (hn : 1 ≤ n) :
    (partitionFunction n : ℤ) =
      ∑ m ∈ Finset.filter (fun m : ℕ => 1 ≤ m) (Finset.range (n + 1)),
        (((-1 : ℤ) ^ (m + 1) *
          (if pentagonal (m : ℤ) ≤ n
            then (partitionFunction (n - pentagonal (m : ℤ)) : ℤ)
            else 0)) +
          ((-1 : ℤ) ^ (m + 1) *
            (if pentagonal (-(m : ℤ)) ≤ n
              then (partitionFunction (n - pentagonal (-(m : ℤ))) : ℤ)
              else 0))) := by
  let F (k : ℤ) : ℤ := (k.negOnePow : ℤ) *
    (if pentagonal k ≤ n then (partitionFunction (n - pentagonal k) : ℤ) else 0)
  have hF : HasSum F 0 := by
    have h := ((PowerSeries.WithPiTopology.hasSum_pentagonalSeries ℤ).mul_left
      (PowerSeries.mk fun j => (partitionFunction j : ℤ))).map (PowerSeries.coeff n)
      (PowerSeries.WithPiTopology.continuous_coeff ℤ n)
    rw [mk_partitionFunction_mul_pentagonalSeries, PowerSeries.coeff_one,
      ite_eq_right (by omega)] at h
    convert h using 1
    funext k
    rw [Function.comp_apply, mul_left_comm, ← zsmul_eq_mul, map_zsmul, smul_eq_mul,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  have hlt (m : ℕ) (hm : m ∉ Finset.range (n + 1)) :
      n < pentagonal (m : ℤ) ∧ n < pentagonal (-(m : ℤ)) := by
    have h1 := two_mul_natCast_pentagonal m
    have h2 := two_mul_natCast_pentagonal_neg m
    rw [Finset.mem_range] at hm
    constructor <;> nlinarith
  have hsum : 0 + F 0 = ∑ m ∈ Finset.range (n + 1), (F m + F (-m)) :=
    hF.nat_add_neg.unique (hasSum_sum_of_ne_finset_zero fun m hm => by
      simp [F, (hlt m hm).1.not_ge, (hlt m hm).2.not_ge])
  have hfilter : Finset.filter (fun m : ℕ => 1 ≤ m) (Finset.range (n + 1)) =
      (Finset.range (n + 1)).erase 0 := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    omega
  have hF0 : F 0 = partitionFunction n := by simp [F, pentagonal_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr n.succ_pos), ← hfilter] at hsum
  have hneg : ∑ m ∈ Finset.range (n + 1) with 1 ≤ m, (F m + F (-m)) = -partitionFunction n := by
    simp only [Nat.cast_zero, neg_zero, hF0] at hsum
    omega
  rw [← neg_eq_iff_eq_neg.mpr hneg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [F, Int.negOnePow_neg, Int.coe_negOnePow_natCast]
  ring

end MetaMathlibExt
