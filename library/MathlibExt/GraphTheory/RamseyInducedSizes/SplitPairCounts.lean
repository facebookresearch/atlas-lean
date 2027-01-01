/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic

/-!
# Traces of fixed-size samples

Counting the trace in a block and the sample outside that block separately yields the one-pair
and two-pair splitting counts without any independence assumption.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- For a block `D ⊆ U` and `t ≤ m`, the number of `m`-subsets of `U` selecting `t` elements of
`D` and satisfying `P` on the outside is `D.card.choose t` times the number of admissible
`(m - t)`-subsets of `U \ D`. -/
public theorem card_fixed_trace_size {α : Type*} [DecidableEq α] (U D : Finset α) {m t : ℕ}
    (hDU : D ⊆ U) (ht : t ≤ m) (P : Finset α → Prop) [DecidablePred P] :
    ((U.powersetCard m).filter fun x => (x ∩ D).card = t ∧ P (x \ D)).card =
      D.card.choose t * (((U \ D).powersetCard (m - t)).filter P).card := by
  rw [← card_powersetCard t D, ← card_product]
  apply card_bij (fun x _ => (x ∩ D, x \ D))
  · intro x hx
    obtain ⟨hxU, hxmt⟩ := mem_powersetCard.mp (mem_filter.mp hx).1
    obtain ⟨hcnt, hp⟩ := (mem_filter.mp hx).2
    have he := card_inter_add_card_sdiff x D
    have hsub : x \ D ⊆ U \ D := fun a ha =>
      mem_sdiff.mpr ⟨hxU (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩
    have hc : (x \ D).card = m - t := by omega
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hcnt⟩,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, hc⟩, hp⟩⟩
  · intro x _ y _ he
    simpa only [sdiff_union_inter] using congrArg (fun z : Finset α × Finset α => z.2 ∪ z.1) he
  · rintro ⟨v, w⟩ hvw
    obtain ⟨hv, hw⟩ := mem_product.mp hvw
    obtain ⟨hvD, hvc⟩ := mem_powersetCard.mp hv
    obtain ⟨hwU, hwc⟩ := mem_powersetCard.mp (mem_filter.mp hw).1
    have hi : (v ∪ w) ∩ D = v := by
      ext a
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨ha | ha, hD⟩
        · exact ha
        · exact ((mem_sdiff.mp (hwU ha)).2 hD).elim
      · exact fun ha => ⟨Or.inl ha, hvD ha⟩
    have hd : (v ∪ w) \ D = w := by
      ext a
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨ha | ha, hD⟩
        · exact (hD (hvD ha)).elim
        · exact ha
      · exact fun ha => ⟨Or.inr ha, (mem_sdiff.mp (hwU ha)).2⟩
    refine ⟨v ∪ w, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hvD.trans hDU)
      (hwU.trans sdiff_subset), ?_⟩, ?_⟩, Prod.ext hi hd⟩
    · have hc := card_inter_add_card_sdiff (v ∪ w) D
      rw [hi, hd, hvc, hwc] at hc
      omega
    · simpa only [hi, hd] using And.intro hvc (mem_filter.mp hw).2

/-- The number of size-`m` samples splitting a specified two-element block in `U`, for `m ≥ 1`. -/
public theorem card_one_split {α : Type*} [DecidableEq α] (U D : Finset α) {m : ℕ}
    (hD : D ⊆ U) (hd : D.card = 2) (hm : 1 ≤ m) :
    ((U.powersetCard m).filter fun x => (x ∩ D).card = 1).card =
      2 * (U.card - 2).choose (m - 1) := by
  simpa [hd, card_sdiff_of_subset hD] using
    card_fixed_trace_size U D hD hm (fun _ => True)

/-- After specifying that a sample splits one pair, the choices for splitting a disjoint
second pair are exactly those for a sample with one fewer draw outside the first pair, with
two choices of the selected endpoint in the first pair. -/
public theorem card_two_splits {α : Type*} [DecidableEq α] (U D E : Finset α) {m : ℕ}
    (hD : D ⊆ U) (hd : D.card = 2) (hDE : Disjoint D E) (hm : 1 ≤ m) :
    ((U.powersetCard m).filter fun x => (x ∩ D).card = 1 ∧ (x ∩ E).card = 1).card =
      2 * (((U \ D).powersetCard (m - 1)).filter fun x => (x ∩ E).card = 1).card := by
  have hremove (x : Finset α) : (x \ D) ∩ E = x ∩ E := by
    ext a
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hD' => disjoint_left.mp hDE hD' h.2⟩, h.2⟩⟩
  simpa only [hremove, hd, Nat.choose_one_right] using
    card_fixed_trace_size U D hD hm (fun x => (x ∩ E).card = 1)

end MathlibExt.GraphTheory.RamseyInducedSizes
