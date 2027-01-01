/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Splitting a separated family at one coordinate

Counting disagreements between ordered pairs relates minimum Hamming distance to the sizes of
the smaller sides of all coordinate cuts. This estimate also applies inside each trace class.
-/

namespace MathlibExt.Combinatorics.VCPacking

open Finset

variable {V : Type*} [DecidableEq V]

/-- Cardinality of the smaller side when a family is split at one coordinate. -/
@[expose] public def cut (F : Finset (Finset V)) (a : V) : ℕ :=
  min (F.filter fun s => a ∈ s).card (F.filter fun s => a ∉ s).card

private theorem sum_sdiff [Fintype V] (F : Finset (Finset V)) :
    ∑ s ∈ F, ∑ t ∈ F, (s \ t).card =
      ∑ a, (F.filter fun s => a ∈ s).card * (F.filter fun s => a ∉ s).card := by
  have dist (s t : Finset V) : (s \ t).card = ∑ a, if a ∈ s ∧ a ∉ t then 1 else 0 := by
    rw [sum_boole]
    congr 1
    ext
    simp
  simp_rw [dist]
  conv_lhs =>
    arg 2; intro s; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [ite_and]
  simp [sum_ite_irrel, sum_const_zero, sum_ite]

/-- If the symmetric difference of each pair of distinct members of a finite family on a finite
set has at least `D` elements, twice the sum of its smaller cut sizes is at least
`D * (F.card - 1)`. -/
public theorem le_two_mul_sum_cut [Fintype V] (F : Finset (Finset V)) (D : ℕ)
    (hD : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → D ≤ (s \ t).card + (t \ s).card) :
    D * (F.card - 1) ≤ 2 * ∑ a, cut F a := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  have row (s) (hs : s ∈ F) : (F.card - 1) * D ≤ ∑ t ∈ F, ((s \ t).card + (t \ s).card) := by
    calc
      _ = ∑ _t ∈ F.erase s, D := by simp [card_erase_of_mem hs]
      _ ≤ ∑ t ∈ F.erase s, ((s \ t).card + (t \ s).card) := sum_le_sum fun t ht =>
        hD _ hs _ (mem_of_mem_erase ht) (ne_of_mem_erase ht).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset ..) (by simp)
  have lb := sum_le_sum row
  have flip : ∑ s ∈ F, ∑ t ∈ F, (t \ s).card = ∑ s ∈ F, ∑ t ∈ F, (s \ t).card := sum_comm
  simp only [sum_add_distrib, flip, sum_sdiff, ← two_mul, sum_const] at lb
  have side (a : V) : (F.filter fun s => a ∈ s).card * (F.filter fun s => a ∉ s).card ≤
      F.card * cut F a := by
    unfold cut
    rcases le_total (F.filter fun s => a ∈ s).card (F.filter fun s => a ∉ s).card with h | h
    · rw [min_eq_left h, mul_comm]
      exact Nat.mul_le_mul_right _ (card_le_card (filter_subset ..))
    · rw [min_eq_right h]
      exact Nat.mul_le_mul_right _ (card_le_card (filter_subset ..))
  have total := sum_le_sum (s := (univ : Finset V)) (fun a _ => side a)
  rw [← mul_sum] at total
  apply Nat.le_of_mul_le_mul_left _ hF.card_pos
  calc
    _ = F.card * ((F.card - 1) * D) := by ring
    _ ≤ _ := lb
    _ ≤ _ := Nat.mul_le_mul_left 2 total
    _ = _ := by ring

end MathlibExt.Combinatorics.VCPacking
