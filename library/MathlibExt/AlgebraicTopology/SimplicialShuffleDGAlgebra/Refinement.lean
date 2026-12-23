/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Complement
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort

/-!
# Refinement of shuffle steps

Enumerate a set of steps in increasing order. Refining it by a second set of steps composes
the two counting projections. Crossings inside the chosen steps are unchanged by enumeration.
-/

public noncomputable section

open CategoryTheory

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

private lemma position_lt_cut {m n : ℕ} {t : Finset (Fin n)} (ht : t.card = m)
    {a : Fin m} {j : Fin (n + 1)} :
    (t.orderEmbOfFin ht a).val < j.val ↔ a.val < (t.filter fun x ↦ x.val < j.val).card := by
  let e := t.orderEmbOfFin ht
  have hcard : (t.filter fun x ↦ x.val < j.val).card =
      (Finset.univ.filter fun i : Fin m ↦ (e i).val < j.val).card := by
    conv_lhs => rw [← t.map_orderEmbOfFin_univ ht, Finset.filter_map, Finset.card_map]
    rfl
  rw [hcard]
  constructor
  · intro h
    have hs : Finset.Iic a ⊆ Finset.univ.filter (fun i : Fin m ↦ (e i).val < j.val) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (e.monotone (Finset.mem_Iic.mp hi)) h⟩
    simpa [Fin.card_Iic] using Finset.card_le_card hs
  · contrapose!
    intro h
    have hs : Finset.univ.filter (fun i : Fin m ↦ (e i).val < j.val) ⊆ Finset.Iio a := by
      intro i hi
      apply Finset.mem_Iio.mpr
      apply e.lt_iff_lt.mp
      exact Nat.lt_of_lt_of_le (Finset.mem_filter.mp hi).2 h
    simpa [Fin.card_Iio] using Finset.card_le_card hs

/-- Counting a subset of an already enumerated set composes the counting projections. -/
lemma countProjection_refine {p m n : ℕ} (t : Finset (Fin n)) (ht : t.card = m)
    (s : Finset (Fin m)) (hs : s.card = p) :
    countProjection t ht ≫ countProjection s hs =
      countProjection (s.map (t.orderEmbOfFin ht).toEmbedding) (by simpa using hs) := by
  ext j
  change (s.filter (fun a ↦ a.val < (t.filter (fun x ↦ x.val < j.val)).card)).card =
    ((s.map (t.orderEmbOfFin ht).toEmbedding).filter (fun x ↦ x.val < j.val)).card
  rw [Finset.filter_map, Finset.card_map]
  exact congrArg Finset.card (Finset.filter_congr fun a _ ↦
    (position_lt_cut (a := a) (j := j) ht).symm)

/-- The number of ordered pairs `(s, d)` with `s ∈ a`, `d ∈ b`, and `d < s`. In the shuffle
matrix entry for `S ⊆ T`, the sign exponent is `crossings S (T ∖ S)`. -/
@[expose] def crossings {α : Type*} [LinearOrder α] (a b : Finset α) : ℕ :=
  ((a ×ˢ b).filter fun v ↦ v.2 < v.1).card

/-- Crossings add when the left block is partitioned. -/
lemma crossings_union_left {α : Type*} [LinearOrder α] {a b : Finset α} (c : Finset α)
    (h : Disjoint a b) : crossings (a ∪ b) c = crossings a c + crossings b c := by
  simp only [crossings, Finset.union_product, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  exact (Finset.disjoint_product.mpr (Or.inl h)).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Crossings add when the right block is partitioned. -/
lemma crossings_union_right {α : Type*} [LinearOrder α] (a : Finset α) {b c : Finset α}
    (h : Disjoint b c) : crossings a (b ∪ c) = crossings a b + crossings a c := by
  simp only [crossings, Finset.product_union, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  exact (Finset.disjoint_product.mpr (Or.inr h)).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- An increasing relabeling of the steps does not change the crossing count. -/
lemma crossings_map {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β) (a b : Finset α) :
    crossings (a.map e.toEmbedding) (b.map e.toEmbedding) = crossings a b := by
  simp only [crossings, ← Finset.prodMap_map_product, Finset.filter_map, Finset.card_map]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ e.lt_iff_lt)

/-- With two complementary blocks, the crossing count is the shuffle exponent. -/
lemma crossings_compl {n : ℕ} (s : Finset (Fin n)) : crossings s sᶜ = inversionCount s := by
  apply Finset.card_equiv (Equiv.prodComm _ _)
  intro ij
  simp [and_assoc, and_left_comm]

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
