/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Ring

/-! # Differences of products in the unit interval

Increasing finitely many factors in `[0, 1]` increases their product by at most the sum
of their individual increases.
-/

namespace Finset

/-- In a partially ordered commutative ring, if `0 ≤ y i ≤ x i ≤ 1` on a finite set `s`,
the difference of the products of `x` and `y` on `s` is at most the sum of their differences. -/
public theorem prod_sub_prod_le_sum {ι R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (s : Finset ι) (x y : ι → R) (hy : ∀ i ∈ s, 0 ≤ y i) (hyx : ∀ i ∈ s, y i ≤ x i)
    (hx : ∀ i ∈ s, x i ≤ 1) : (∏ i ∈ s, x i) - ∏ i ∈ s, y i ≤ ∑ i ∈ s, (x i - y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    have rest {i} (hi : i ∈ s) : i ∈ insert a s := mem_insert_of_mem hi
    have ha := mem_insert_self a s
    have hX : ∏ i ∈ s, x i ≤ 1 := prod_le_one₀
      (fun i hi => (hy i (rest hi)).trans (hyx i (rest hi))) (fun i hi => hx i (rest hi))
    have hXY := prod_le_prod₀ (s := s) (fun i hi => hy i (rest hi)) (fun i hi => hyx i (rest hi))
    rw [prod_insert h, prod_insert h, sum_insert h]
    calc
      _ = (x a - y a) * (∏ i ∈ s, x i) + y a * ((∏ i ∈ s, x i) - ∏ i ∈ s, y i) := by ring
      _ ≤ (x a - y a) + ((∏ i ∈ s, x i) - ∏ i ∈ s, y i) := add_le_add
        (mul_le_of_le_one_right (sub_nonneg.mpr (hyx a ha)) hX)
        (mul_le_of_le_one_left (sub_nonneg.mpr hXY) ((hyx a ha).trans (hx a ha)))
      _ ≤ _ := add_le_add_right (ih (fun i hi => hy i (rest hi))
        (fun i hi => hyx i (rest hi)) (fun i hi => hx i (rest hi))) _

end Finset
