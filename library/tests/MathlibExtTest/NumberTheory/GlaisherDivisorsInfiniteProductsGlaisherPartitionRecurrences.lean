/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherPartitionRecurrences
import Mathlib.Tactic.NormNum

/-!
# Tests of the partition recurrences

The recurrences determine the even-part and distinct-part partition counts and the
overpartition count at four, using their initial values and both odd and even indices.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 10.
-/

namespace MathlibExtTest.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherPartitionRecurrences

open MetaMathlibExt

set_option quotPrecheck false in
local notation "pe" m:max =>
  ((Finset.card (Finset.filter (fun π : Nat.Partition m => ∀ i ∈ π.parts, Even i)
    Finset.univ) : ℕ) : ℤ)
local notation "pd" m:max => ((Finset.card (Nat.Partition.distincts m) : ℕ) : ℤ)
local notation "pbar" m:max => (Nat.card (Nat.Overpartition m) : ℤ)

example : pe 4 = 2 := by
  have h0 : pe 0 = 1 := by
    simp [Nat.Partition.partition_zero_parts]
  have hd1 : Nat.divisors 1 = {1} := by decide +kernel
  have hd2 : Nat.divisors 2 = {1, 2} := by decide +kernel
  have hd3 : Nat.divisors 3 = {1, 3} := by decide +kernel
  have hd4 : Nat.divisors 4 = {1, 2, 4} := by decide +kernel
  have h1 := (glaisher_partition_recurrences 1).1.1
  have h2 := (glaisher_partition_recurrences 2).1.1
  have h3 := (glaisher_partition_recurrences 3).1.1
  have h4 := (glaisher_partition_recurrences 4).1.1.trans
    (glaisher_partition_recurrences 4).1.2
  norm_num [Finset.sum_Icc_succ_top, hd1, hd2, hd3, hd4, h0,
    ArithmeticFunction.sigma_one_apply] at h1 h2 h3 h4
  norm_num [Finset.sum_filter, even_iff_two_dvd, Nat.odd_iff, Nat.reduceSub,
    Nat.reduceAdd] at h1 h2 h3 h4
  simp only [← even_iff_two_dvd] at h2 h4
  change (Finset.card (Finset.filter (fun π : Nat.Partition 2 =>
    ∀ i ∈ π.parts, Even i) Finset.univ)) = 1 at h2
  change (4 : ℤ) * pe 4 = 2 * (pe 2 + 3) at h4
  omega

example : pd 4 = 2 := by
  have h0 : pd 0 = 1 := by
    simp [Nat.Partition.distincts, Nat.Partition.partition_zero_parts]
  have hd1 : Nat.divisors 1 = {1} := by decide +kernel
  have hd2 : Nat.divisors 2 = {1, 2} := by decide +kernel
  have hd3 : Nat.divisors 3 = {1, 3} := by decide +kernel
  have hd4 : Nat.divisors 4 = {1, 2, 4} := by decide +kernel
  have h1 := (glaisher_partition_recurrences 1).2.1.1
  have h2 := (glaisher_partition_recurrences 2).2.1.1.trans
    (glaisher_partition_recurrences 2).2.1.2.1
  have h3 := ((glaisher_partition_recurrences 3).2.1.1.trans
    (glaisher_partition_recurrences 3).2.1.2.1).trans
    (glaisher_partition_recurrences 3).2.1.2.2
  have h4 := ((glaisher_partition_recurrences 4).2.1.1.trans
    (glaisher_partition_recurrences 4).2.1.2.1).trans
    (glaisher_partition_recurrences 4).2.1.2.2
  norm_num [Finset.sum_Icc_succ_top, hd1, hd2, hd3, hd4, h0,
    ArithmeticFunction.sigma_one_apply, Nat.Partition.odds,
    Nat.Partition.partition_zero_parts] at h1 h2 h3 h4
  norm_num [Finset.sum_filter, even_iff_two_dvd, Nat.odd_iff, Nat.reduceSub,
    Nat.reduceAdd] at h1 h2 h3 h4
  change (Nat.Partition.distincts 1).card =
    (Nat.Partition.restricted 0 (fun x ↦ x % 2 = 1)).card at h1
  simp only [Nat.Partition.restricted, Nat.Partition.partition_zero_parts, Multiset.notMem_zero,
    IsEmpty.forall_iff, implies_true, Finset.filter_true, Finset.univ_unique,
    Finset.card_singleton] at h1
  change (2 : ℤ) * pd 2 = pd 1 + 1 at h2
  change (3 : ℤ) * pd 3 = pd 2 + pd 1 + 4 at h3
  change (4 : ℤ) * pd 4 = pd 3 + pd 2 + 4 * pd 1 + 1 at h4
  omega

example : pbar 4 = 14 := by
  let : Unique (Nat.Overpartition 0) :=
    { default := Nat.Overpartition.ofPartition default
      uniq := fun O ↦ Nat.Overpartition.eq_of_zero O _ }
  have h0 : pbar 0 = 1 := by simp
  have hd1 : Nat.divisors 1 = {1} := by decide +kernel
  have hd2 : Nat.divisors 2 = {1, 2} := by decide +kernel
  have hd3 : Nat.divisors 3 = {1, 3} := by decide +kernel
  have hd4 : Nat.divisors 4 = {1, 2, 4} := by decide +kernel
  have h1 := (glaisher_partition_recurrences 1).2.2.1
  have h2 := (glaisher_partition_recurrences 2).2.2.1
  have h3 := (glaisher_partition_recurrences 3).2.2.1.trans
    (glaisher_partition_recurrences 3).2.2.2
  have h4 := (glaisher_partition_recurrences 4).2.2.1.trans
    (glaisher_partition_recurrences 4).2.2.2
  norm_num [Finset.sum_Icc_succ_top, hd1, hd2, hd3, hd4, h0,
    ArithmeticFunction.sigma_one_apply] at h1 h2 h3 h4
  norm_num [Finset.sum_filter, even_iff_two_dvd, Nat.odd_iff, Nat.reduceSub,
    Nat.reduceAdd] at h1 h2 h3 h4
  rw [Nat.card_eq_fintype_card]
  omega

end MathlibExtTest.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherPartitionRecurrences
