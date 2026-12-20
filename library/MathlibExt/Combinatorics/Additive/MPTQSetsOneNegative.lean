/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MPTQSetsSmall

/-!
# Five-element sets with one negative element

Adjoining a negative element to four positive elements adds at most four products if its
square is already a product, and at most five otherwise. The first orientation of the mixed
quotients supplies four new values. If the square is new, the reverse orientation supplies
four more, since an overlap would express the square as an old product.

## References

* [Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*, INTEGERS 24 (2024),
  Article A96, Lemma 4, pp. 4–5, using Lemma 1](https://math.colgate.edu/~integers/y96/y96.pdf#page=4)
-/

namespace MetaMathlibExt

open scoped Pointwise

/-- **Five-element sets with one negative element are not MPTQ sets.** If $A$ is a set of five
real numbers exactly one of which is negative, then $A$ is not an MPTQ set.

The source assumes the elements are nonzero; this is not needed, since a set containing $0$ is
never an MPTQ set.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Lemma 4 (`integers-2024-A96-lem-4`). -/
public theorem not_isMPTQSet_of_card_five_one_neg {A : Finset ℝ} (hcard : A.card = 5)
    (hneg : (A.filter (· < 0)).card = 1) : ¬ IsMPTQSet A := by
  classical
  by_cases hzero : (0 : ℝ) ∈ A
  · exact not_isMPTQSet_of_zero_mem hzero
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hneg
  have hzmem : z ∈ A ∧ z < 0 := Finset.mem_filter.mp (hz.symm ▸ Finset.mem_singleton_self z)
  have hz0 : z ≠ 0 := hzmem.2.ne
  let B := A.erase z
  have hB : B.card = 4 := by rw [Finset.card_erase_of_mem hzmem.1, hcard]
  have hA : insert z B = A := Finset.insert_erase hzmem.1
  have hpos (a : ℝ) (ha : a ∈ B) : 0 < a := by
    obtain ⟨haz, haA⟩ := Finset.mem_erase.mp ha
    refine lt_of_le_of_ne (le_of_not_gt ?_) (fun h => hzero (h.symm ▸ haA))
    intro han
    have hf : a ∈ A.filter (· < 0) := Finset.mem_filter.mpr ⟨haA, han⟩
    rw [hz] at hf
    exact haz (Finset.mem_singleton.mp hf)
  have hnotB : ¬ IsMPTQSet B := not_isMPTQSet_of_card_le_four hB.le
  let P := (B * B) ∪ B.image (z * ·)
  have hP : P.card ≤ (B * B).card + 4 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_image_le.trans_eq hB) _)
  have hmul : insert z B * insert z B ⊆ insert (z * z) P := by
    intro q hq
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hq
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨a, ha, mul_comm _ _⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mul_mem_mul ha hb))
  let L := B.image (· / z)
  let R := B.image (z / ·)
  have hL : L.card = 4 :=
    (Finset.card_image_of_injective _ fun _ _ => (div_left_inj₀ hz0).mp).trans hB
  have hLneg (q : ℝ) (hq : q ∈ L) : q < 0 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    exact div_neg_of_pos_of_neg (hpos a ha) hzmem.2
  have hQpos (q : ℝ) (hq : q ∈ B / B) : 0 < q := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_div.mp hq
    exact div_pos (hpos a ha) (hpos b hb)
  have hQL : Disjoint (B / B) L :=
    Finset.disjoint_left.mpr fun q hq hl => (hQpos q hq).not_gt (hLneg q hl)
  have hBsub : B ⊆ insert z B := fun _ h => Finset.mem_insert_of_mem h
  have hQLsub : (B / B) ∪ L ⊆ insert z B / insert z B := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Finset.div_subset_div hBsub hBsub hq
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.div_mem_div (hBsub ha) (Finset.mem_insert_self _ _)
  rw [← hA]
  by_cases hsq : z * z ∈ B * B
  · -- The square is already counted, so the first four mixed quotients suffice.
    have hzP : z * z ∈ P := Finset.mem_union_left _ hsq
    rw [Finset.insert_eq_of_mem hzP] at hmul
    refine not_isMPTQSet_insert_of_le hnotB ((Finset.card_le_card hmul).trans hP) ?_ le_rfl
    simpa only [Finset.card_union_of_disjoint hQL, hL] using Finset.card_le_card hQLsub
  · -- The two orientations can overlap only if the square is an old product.
    have hR : R.card = 4 := by
      refine (Finset.card_image_of_injOn ?_).trans hB
      intro a ha b hb hab
      exact ((div_eq_div_iff (hpos a ha).ne' (hpos b hb).ne').mp hab
        |> mul_left_cancel₀ hz0).symm
    have hRsub : R ⊆ insert z B / insert z B := by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.div_mem_div (Finset.mem_insert_self _ _) (hBsub ha)
    have hQLR : Disjoint ((B / B) ∪ L) R := by
      refine Finset.disjoint_left.mpr ?_
      intro q hq hr
      obtain ⟨b, hb, hbq⟩ := Finset.mem_image.mp hr
      rcases Finset.mem_union.mp hq with hq | hq
      · exact (hQpos q hq).not_gt (hbq ▸ div_neg_of_neg_of_pos hzmem.2 (hpos b hb))
      · obtain ⟨a, ha, haq⟩ := Finset.mem_image.mp hq
        have hab : a * b = z * z := (div_eq_div_iff hz0 (hpos b hb).ne').mp (haq.trans hbq.symm)
        exact hsq (Finset.mem_mul.mpr ⟨a, ha, b, hb, hab⟩)
    refine not_isMPTQSet_insert_of_le (n := 5) (m := 8) hnotB ?_ ?_ (by decide)
    · calc
        (insert z B * insert z B).card ≤ (insert (z * z) P).card := Finset.card_le_card hmul
        _ ≤ P.card + 1 := Finset.card_insert_le _ _
        _ ≤ (B * B).card + 5 := Nat.add_le_add_right hP 1
    · have hc := Finset.card_le_card (Finset.union_subset hQLsub hRsub)
      simpa only [Finset.card_union_of_disjoint hQLR, Finset.card_union_of_disjoint hQL, hL, hR]
        using hc

end MetaMathlibExt
