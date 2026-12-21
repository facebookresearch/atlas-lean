/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Partition.Finpartition

/-!
# Merging a set of blocks of a finite set partition

`Finpartition.mergeParts P K hK hne` merges a nonempty set `K` of parts of the partition `P`
into one part, their union `K.sup id`, and keeps the other parts. For `2 ≤ #K` this is a
*multiple merger*: the result coarsens `P` and has exactly one part that is not a part of `P`.
Conversely, every partition `Q` that coarsens `P` and has exactly one part `C` that is not a part
of `P` merges the parts of `P` inside `C`, of which there are at least two. So the multiple
mergers of `P` correspond to the sets of at least two of its parts; a merger of `k` of the `b`
parts leaves `b + 1 - k` parts. Merging two parts is `Finpartition.IsPairMerge`
(`MathlibExt.Combinatorics.Finpartition.PairMerge`).

## Main definitions

* `Finpartition.mergeParts`: merge a nonempty set of parts into one.

## Main results

* `Finpartition.sup_notMem_parts`: the union of at least two parts is not a part.
* `Finpartition.le_mergeParts`: merging coarsens the partition.
* `Finpartition.mergeParts_sdiff`: for `2 ≤ #K`, the union of `K` is the only new part.
* `Finpartition.card_mergeParts`: merging `k ≥ 2` of `b` parts leaves `b + 1 - k` parts.
* `Finpartition.subset_sup_iff_mem`: a part lies in the union of `K` only if it belongs to `K`;
  with `Finpartition.mergeParts_sdiff`, `K` is recovered from the merger when `2 ≤ #K`.
* `Finpartition.eq_mergeParts`: a coarsening with exactly one new part `C` merges the parts
  inside `C`, at least two of them.
-/

@[expose] public section

open Finset

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- **Merging a set of blocks into one.** For a nonempty set `K` of parts of the partition `P`,
the partition whose parts are the union `K.sup id` of the parts in `K` and the parts of `P` not in
`K`. Its properties are separate results, not part of the definition: it coarsens `P`
(`le_mergeParts`); for `2 ≤ #K`, `K.sup id` is its only part that is not a part of `P`
(`mergeParts_sdiff`) and it has `#P.parts + 1 - #K` parts (`card_mergeParts`); and every
partition that coarsens `P` and has exactly one part that is not a part of `P` is of this form
(`eq_mergeParts`). -/
def mergeParts (P : Finpartition s) (K : Finset (Finset α)) (hK : K ⊆ P.parts)
    (hne : K.Nonempty) : Finpartition s where
  parts := insert (K.sup id) (P.parts \ K)
  supIndep := by
    refine Set.PairwiseDisjoint.supIndep ?_
    rw [coe_insert]
    refine (P.disjoint.subset (coe_subset.2 sdiff_subset)).insert fun j hj _ => ?_
    obtain ⟨hjP, hjK⟩ := mem_sdiff.1 (mem_coe.1 hj)
    exact Finset.disjoint_sup_left.2 fun A hA =>
      P.disjoint (hK hA) hjP fun h => hjK (h ▸ hA)
  sup_parts := by
    rw [sup_insert, id_eq, ← sup_union, union_sdiff_of_subset hK, P.sup_parts]
  bot_notMem := by
    obtain ⟨A, hA⟩ := hne
    rw [mem_insert, not_or]
    refine ⟨fun h => P.ne_bot (hK hA) (le_bot_iff.1 (h ▸ le_sup (f := id) hA)), fun h => ?_⟩
    exact P.bot_notMem (mem_sdiff.1 h).1

/-- A part of `P` lies in the union of a set `K` of parts of `P` if and only if it belongs to
`K`. As a consequence, not stated here, `K` is recovered from its union `K.sup id`; for `2 ≤ #K`
that union is the only part of `mergeParts P K` that is not a part of `P` (`mergeParts_sdiff`),
so `mergeParts P K` determines `K`. -/
theorem subset_sup_iff_mem {P : Finpartition s} {K : Finset (Finset α)} (hK : K ⊆ P.parts)
    {A : Finset α} (hA : A ∈ P.parts) : A ⊆ K.sup id ↔ A ∈ K := by
  refine ⟨fun h => by_contra fun hAK => P.ne_bot hA ?_, fun h => le_sup (f := id) h⟩
  have hd : Disjoint A (K.sup id) := Finset.disjoint_sup_right.2 fun B hB =>
    P.disjoint hA (hK hB) fun hAB => hAK (hAB ▸ hB)
  exact hd.eq_bot_of_le h

/-- The union of a set of at least two parts of a partition is not a part. -/
theorem sup_notMem_parts {P : Finpartition s} {K : Finset (Finset α)} (hK : K ⊆ P.parts)
    (h2 : 2 ≤ #K) : K.sup id ∉ P.parts := by
  intro hS
  have hall : ∀ A ∈ K, A = K.sup id := fun A hA =>
    by_contra fun hne => P.ne_bot (hK hA)
      ((P.disjoint (hK hA) hS hne).eq_bot_of_le (le_sup (f := id) hA))
  have : #K ≤ 1 := card_le_one.2 fun A hA B hB => (hall A hA).trans (hall B hB).symm
  omega

/-- For `2 ≤ #K`, the union of the merged parts is the only part of `mergeParts P K` that is not a
part of `P`. -/
theorem mergeParts_sdiff {P : Finpartition s} {K : Finset (Finset α)} (hK : K ⊆ P.parts)
    (hne : K.Nonempty) (h2 : 2 ≤ #K) : (mergeParts P K hK hne).parts \ P.parts = {K.sup id} := by
  change insert (K.sup id) (P.parts \ K) \ P.parts = _
  rw [insert_sdiff_of_notMem _ (sup_notMem_parts hK h2), sdiff_eq_empty_iff_subset.2 sdiff_subset,
    insert_empty]

/-- Merging parts coarsens the partition: `P` refines `mergeParts P K`. -/
theorem le_mergeParts {P : Finpartition s} {K : Finset (Finset α)} (hK : K ⊆ P.parts)
    (hne : K.Nonempty) : P ≤ mergeParts P K hK hne := by
  intro A hA
  by_cases hAK : A ∈ K
  · exact ⟨K.sup id, mem_insert_self _ _, le_sup (f := id) hAK⟩
  · exact ⟨A, mem_insert_of_mem (mem_sdiff.2 ⟨hA, hAK⟩), le_rfl⟩

/-- Merging `k ≥ 2` of the `b` parts of a partition leaves `b + 1 - k` parts:
`#(mergeParts P K).parts + #K = #P.parts + 1`. -/
theorem card_mergeParts {P : Finpartition s} {K : Finset (Finset α)} (hK : K ⊆ P.parts)
    (hne : K.Nonempty) (h2 : 2 ≤ #K) :
    #(mergeParts P K hK hne).parts + #K = #P.parts + 1 := by
  change #(insert (K.sup id) (P.parts \ K)) + #K = _
  rw [card_insert_of_notMem fun h => sup_notMem_parts hK h2 (mem_sdiff.1 h).1,
    card_sdiff_of_subset hK]
  have := card_le_card hK
  omega

/-- **A coarsening with one new part merges a set of parts.** Let `P` refine `Q`, with exactly
one part `C` of `Q` that is not a part of `P` (`Q.parts \ P.parts = {C}`). Then the parts of `P`
inside `C` are at least two, `C` is their union, and `Q` is `P` with exactly these parts merged
(`mergeParts`). -/
theorem eq_mergeParts {P Q : Finpartition s} (hPQ : P ≤ Q) {C : Finset α}
    (hC : Q.parts \ P.parts = {C}) :
    ∃ (hK : P.parts.filter (· ⊆ C) ⊆ P.parts) (hne : (P.parts.filter (· ⊆ C)).Nonempty),
      2 ≤ #(P.parts.filter (· ⊆ C)) ∧ (P.parts.filter (· ⊆ C)).sup id = C ∧
        Q = mergeParts P (P.parts.filter (· ⊆ C)) hK hne := by
  have hCQ : C ∈ Q.parts := (mem_sdiff.1 (hC ▸ mem_singleton_self C)).1
  have hCP : C ∉ P.parts := (mem_sdiff.1 (hC ▸ mem_singleton_self C)).2
  -- a part of `Q` other than `C` is a part of `P`
  have hQP : ∀ D ∈ Q.parts, D ≠ C → D ∈ P.parts := fun D hD hDC => by
    by_contra hDP
    exact hDC (mem_singleton.1 (hC ▸ mem_sdiff.2 ⟨hD, hDP⟩))
  -- a part of `P` meeting `C` lies in `C`
  have hsub : ∀ A ∈ P.parts, ∀ x ∈ A, x ∈ C → A ⊆ C := fun A hA x hxA hxC => by
    obtain ⟨D, hD, hAD⟩ := hPQ hA
    by_cases hDC : D = C
    · exact hDC ▸ hAD
    · exact absurd hxC (Finset.disjoint_left.1 (Q.disjoint hD hCQ hDC) (hAD hxA))
  set K := P.parts.filter (· ⊆ C)
  have hK : K ⊆ P.parts := filter_subset _ _
  have hsup : K.sup id = C := by
    refine le_antisymm (Finset.sup_le fun A hA => (mem_filter.1 hA).2) fun x hxC => ?_
    obtain ⟨A, hA, hxA⟩ := P.exists_mem (Q.le hCQ hxC)
    exact mem_sup.2 ⟨A, mem_filter.2 ⟨hA, hsub A hA x hxA hxC⟩, hxA⟩
  have hne : K.Nonempty := by
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hCQ
    obtain ⟨A, hA, hxA⟩ := P.exists_mem (Q.le hCQ hx)
    exact ⟨A, mem_filter.2 ⟨hA, hsub A hA x hxA hx⟩⟩
  have h2 : 2 ≤ #K := by
    by_contra h
    obtain ⟨A, hKA⟩ := card_eq_one.1 (le_antisymm (by omega) (card_pos.2 hne))
    have hAK : A ∈ K := hKA ▸ mem_singleton_self A
    have hCA : C = A := by rw [← hsup, hKA, sup_singleton, id]
    exact hCP (hCA ▸ (mem_filter.1 hAK).1)
  refine ⟨hK, hne, h2, hsup, Finpartition.ext ?_⟩
  change Q.parts = insert (K.sup id) (P.parts \ K)
  rw [hsup]
  ext D
  rw [mem_insert, mem_sdiff, mem_filter]
  constructor
  · intro hD
    by_cases hDC : D = C
    · exact Or.inl hDC
    · exact Or.inr ⟨hQP D hD hDC, fun ⟨_, hDsub⟩ =>
        Q.ne_bot hD ((Q.disjoint hD hCQ hDC).eq_bot_of_le hDsub)⟩
  · rintro (rfl | ⟨hDP, hDC⟩)
    · exact hCQ
    · obtain ⟨E, hE, hDE⟩ := hPQ hDP
      have hEC : E ≠ C := fun h => hDC ⟨hDP, h ▸ hDE⟩
      have hEP := hQP E hE hEC
      by_cases hDE' : D = E
      · exact hDE' ▸ hE
      · exact absurd ((P.disjoint hDP hEP hDE').eq_bot_of_le hDE) (P.ne_bot hDP)

end Finpartition
