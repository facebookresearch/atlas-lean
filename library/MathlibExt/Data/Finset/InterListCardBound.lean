/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Data.Finset.Card

/-!
# Intersecting a finset with a list of finsets

For a finset `A` and a list `B` of finsets, `∑_{C ∈ B} |A ∩ C| ≤ |A ∩ ⋂ B| + (|B| - 1) |A|` (a
Bonferroni-type bound; the iterated intersection is computed as a left fold).

## Main declarations

* `Finset.sum_card_inter_le_card_foldl_inter_add`
-/

@[expose] public section

namespace Finset

/-- `∑_{C ∈ B} |A ∩ C| ≤ |B.foldl (· ∩ ·) A| + (B.length - 1) * |A|`. -/
theorem sum_card_inter_le_card_foldl_inter_add {α : Type*} [DecidableEq α] (A : Finset α)
    (B : List (Finset α)) :
    (B.map (fun C => (A ∩ C).card)).sum ≤
      (B.foldl (fun X C => X ∩ C) A).card +
        (B.length - 1) * A.card := by
  have aux :
      ∀ (L : List (Finset α)) (X : Finset α), X ⊆ A →
        X.card + (L.map (fun C => (A ∩ C).card)).sum ≤
          (L.foldl (fun U C => U ∩ C) X).card +
            L.length * A.card := by
    intro L
    induction L with
    | nil =>
        intro X hX
        simp
    | cons C L ih =>
        intro X hX
        have hcard := card_inter_add_card_union X (A ∩ C)
        rw [← inter_assoc, inter_eq_left.mpr hX] at hcard
        have hunion : (X ∪ (A ∩ C)).card ≤ A.card :=
          card_le_card (union_subset hX inter_subset_left)
        have htail := ih (X ∩ C) (inter_subset_left.trans hX)
        rw [List.map_cons, List.sum_cons, List.foldl_cons, List.length_cons, Nat.succ_mul]
        omega
  cases B with
  | nil =>
      simp
  | cons C L =>
      change
        (A ∩ C).card +
            (L.map (fun D => (A ∩ D).card)).sum ≤
          (L.foldl (fun U D => U ∩ D) (A ∩ C)).card +
            L.length * A.card
      exact aux L (A ∩ C) Finset.inter_subset_left

end Finset
