/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.Interval
import all MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import all MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-! # Pentagonal recurrence for partitions into distinct parts -/

namespace MetaMathlibExt

open PowerSeries distinctEvenPartsSquareAux overpartitionOdd_square_recurrence
open scoped BigOperators PowerSeries.WithPiTopology

private noncomputable def distinctSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => ((Nat.Partition.distincts n).card : ℤ)

private lemma distinct_hasProd :
    HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (i + 1)) distinctSeries := by
  simpa [distinctSeries, Nat.Partition.countRestricted_two, Finset.sum_range_succ] using
    Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide)

private lemma distinct_mul_euler :
    distinctSeries * pentagonalSeries ℤ = expand 2 two_ne_zero (pentagonalSeries ℤ) := by
  have hE := WithPiTopology.hasProd_one_sub_X_pow ℤ
  apply (distinct_hasProd.mul hE).unique
  refine (hE.map _ (continuous_expand (k := 2) two_ne_zero)).congr_fun fun j => ?_
  change (1 + X ^ (j + 1)) * (1 - X ^ (j + 1)) =
    expand 2 two_ne_zero (R := ℤ) (1 - X ^ (j + 1))
  rw [map_sub, map_one, map_pow, expand_X, ← pow_mul, Nat.mul_comm 2 (j + 1), pow_mul]
  ring

private lemma expanded_mul_distinct :
    expand 2 two_ne_zero (pentagonalSeries ℤ) * distinctSeries = triangularSeries := by
  have hE : pentagonalSeries ℤ ≠ 0 := by
    intro h0
    have hc := PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℤ) (0 : ℤ)
    simp [h0] at hc
  apply mul_right_cancel₀ hE
  rw [mul_assoc, distinct_mul_euler]
  simpa only [pow_two] using triangular_mul_euler.symm

/-- **Pentagonal recurrence for partitions into distinct parts.** Let $\operatorname{pd}(m)$ be the
number of partitions of $m$ into distinct parts. For every $n \ge 0$, the sum
$\sum_k (-1)^k \operatorname{pd}(n - k(3k+1))$ over the integers $k$ with $k(3k+1) \le n$ equals
$1$ if $n = m(m+1)/2$ for some integer $m \ge 0$, and $0$ otherwise.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Corollary 5 (`integers-2026-A60-cor-5`). -/
public theorem distincts_pentagonal_recurrence (n : ℕ) :
    ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k : ℤ => k * (3 * k + 1) ≤ (n : ℤ)),
        (-1 : ℤ) ^ k.natAbs
          * ((Nat.Partition.distincts (n - (k * (3 * k + 1)).toNat)).card : ℤ)
      = if n ∈ (Finset.range (n + 1)).image (fun m => m * (m + 1) / 2) then 1 else 0 := by
  have h₂ (k : ℤ) : k * (3 * k + 1) = ((2 * pentagonal (-k) : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, two_mul_natCast_pentagonal_neg]
  have h₂le (k : ℤ) : k * (3 * k + 1) ≤ (n : ℤ) ↔ 2 * pentagonal (-k) ≤ n := by
    rw [h₂, Int.ofNat_le]
  have h₂nat (k : ℤ) : (k * (3 * k + 1)).toNat = 2 * pentagonal (-k) := by
    rw [h₂, Int.toNat_natCast]
  have h := (coeff_expanded_pentagonal_mul 2 two_ne_zero distinctSeries n).symm.trans
    ((congrArg (coeff n) expanded_mul_distinct).trans (coeff_triangularSeries n))
  simp only [h₂le]
  simp only [distinctSeries, coeff_mk] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun k _ => by rw [h₂nat k]

end MetaMathlibExt
