/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# A fixpoint partition of a set system of degree at most two

Let each `u` of a finite set `Ui` carry a set `T u`, and let each element of a finite set `L2`
lie in at most two of the sets `T u` with `u ∈ Ui`. Put into `U₁` the `u` whose set `T u` misses
`L2`. Among the others, move to `U₂`, while possible, some `u` with at most one element of `L2`
left in `T u`, and move that element to `E₂`; the `u` that remain form `U₃`, the elements left in
their sets form `E₃`, and the rest of `L2` forms `E₁`. This gives partitions
`Ui = U₁ ∪ U₂ ∪ U₃` and `L2 = E₁ ∪ E₂ ∪ E₃` with `|E₂| ≤ |U₂|` and `|U₃| ≤ |E₃|`, in which no
set `T u` with `u ∈ U₁ ∪ U₂` meets `E₁ ∪ E₃` and every `T u` with `u ∈ U₃` has at least two
elements in `E₃` (`SetFamily.exists_fixpoint_partition`).
-/

@[expose] public section

namespace SetFamily

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (T : α → Finset β)

/-- Disjoint splits of `Ui` into `U1, U2, U3` and of `L2` into `E1, E2, E3` as listed below. -/
structure IsFixpointPartition (Ui : Finset α) (L2 : Finset β) (U1 U2 U3 : Finset α)
    (E1 E2 E3 : Finset β) : Prop where
  /-- `U1`, `U2` and `U3` are pairwise disjoint. -/
  disjoint_U : Disjoint U1 U2 ∧ Disjoint U1 U3 ∧ Disjoint U2 U3
  /-- `U1`, `U2` and `U3` cover `Ui`. -/
  union_U : U1 ∪ U2 ∪ U3 = Ui
  /-- `E1`, `E2` and `E3` are pairwise disjoint. -/
  disjoint_E : Disjoint E1 E2 ∧ Disjoint E1 E3 ∧ Disjoint E2 E3
  /-- `E1`, `E2` and `E3` cover `L2`. -/
  union_E : E1 ∪ E2 ∪ E3 = L2
  /-- `E2` has at most as many elements as `U2`. -/
  card_E2_le : E2.card ≤ U2.card
  /-- `U3` has at most as many elements as `E3`. -/
  card_U3_le : U3.card ≤ E3.card
  /-- The sets `T u` with `u ∈ U1 ∪ U2` miss `E1 ∪ E3`. -/
  inter_eq_empty : ∀ u ∈ U1 ∪ U2, T u ∩ (E1 ∪ E3) = ∅
  /-- The sets `T u` with `u ∈ U3` have at least two elements in `E3`. -/
  two_le_card : ∀ u ∈ U3, 2 ≤ (T u ∩ E3).card

namespace Internal

/-- The fixpoint of the procedure: the moved `U2`, `E2`, and two elements left for the others. -/
private theorem exists_fixpoint (D : Finset α) (Rm : Finset β) :
    ∃ U2 ⊆ D, ∃ E2 ⊆ Rm, E2.card ≤ U2.card ∧ (∀ u ∈ U2, T u ∩ (Rm \ E2) = ∅) ∧
      ∀ u ∈ D \ U2, 2 ≤ (T u ∩ (Rm \ E2)).card := by
  induction hD : D.card using Nat.strong_induction_on generalizing D Rm with
  | _ n ih =>
      by_cases h : ∃ u ∈ D, (T u ∩ Rm).card ≤ 1
      · obtain ⟨u, hu, hle⟩ := h
        obtain ⟨U2, hU2, E2, hE2, hcard, hclean, hdirty⟩ :=
          ih (D.erase u).card (by have := card_pos.mpr ⟨u, hu⟩; rw [card_erase_of_mem hu]; omega)
            (D.erase u) (Rm \ (T u ∩ Rm)) rfl
        have huU2 : u ∉ U2 := fun h => notMem_erase u D (hU2 h)
        have hrm : Rm \ (T u ∩ Rm ∪ E2) = (Rm \ (T u ∩ Rm)) \ E2 := by
          ext x
          simp only [mem_sdiff, mem_union, mem_inter]
          tauto
        refine ⟨insert u U2, insert_subset hu (hU2.trans (erase_subset _ _)), T u ∩ Rm ∪ E2,
          union_subset inter_subset_right (hE2.trans sdiff_subset), ?_, ?_, ?_⟩
        · rw [card_insert_of_notMem huU2]
          exact (card_union_le _ _).trans (by omega)
        · intro v hv
          rcases mem_insert.mp hv with rfl | hv
          · ext x
            simp only [mem_inter, mem_sdiff, mem_union, notMem_empty, iff_false]
            tauto
          · rw [hrm]
            exact hclean v hv
        · intro v hv
          have hv' : v ∈ D.erase u \ U2 := by
            simp only [mem_sdiff, mem_insert, mem_erase, not_or] at hv ⊢
            exact ⟨⟨hv.2.1, hv.1⟩, hv.2.2⟩
          rw [hrm]
          exact hdirty v hv'
      · refine ⟨∅, empty_subset _, ∅, empty_subset _, by simp, by simp, ?_⟩
        intro u hu
        rw [sdiff_empty]
        rw [sdiff_empty] at hu
        by_contra hlt
        exact h ⟨u, hu, by omega⟩

end Internal

/-- If each `j ∈ L2` is in at most two `T u`, `u ∈ Ui`, an `IsFixpointPartition` exists. -/
theorem exists_fixpoint_partition (Ui : Finset α) (L2 : Finset β)
    (hT : ∀ j ∈ L2, (Ui.filter fun u => j ∈ T u).card ≤ 2) :
    ∃ U1 U2 U3 : Finset α, ∃ E1 E2 E3 : Finset β,
      IsFixpointPartition T Ui L2 U1 U2 U3 E1 E2 E3 := by
  set D := Ui.filter fun u => (T u ∩ L2).Nonempty with hD
  obtain ⟨U2, hU2, E2, hE2, hcard, hclean, hdirty⟩ := Internal.exists_fixpoint T D L2
  set U3 := D \ U2 with hU3
  set E3 := (L2 \ E2).filter fun j => ∃ u ∈ U3, j ∈ T u with hE3
  set E1 := (L2 \ E2) \ E3 with hE1
  set U1 := Ui \ D with hU1
  have hDUi : D ⊆ Ui := filter_subset _ _
  have hE3sub : E3 ⊆ L2 \ E2 := filter_subset _ _
  have hinter : ∀ u ∈ U3, T u ∩ E3 = T u ∩ (L2 \ E2) := by
    intro u hu
    refine Subset.antisymm (inter_subset_inter_left hE3sub) fun j hj => ?_
    obtain ⟨hjT, hjL⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨hjT, mem_filter.mpr ⟨hjL, u, hu, hjT⟩⟩
  refine ⟨U1, U2, U3, E1, E2, E3, ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, hcard, ?_, ?_, ?_⟩⟩
  · exact disjoint_left.mpr fun u hu1 hu2 => (mem_sdiff.mp hu1).2 (hU2 hu2)
  · exact disjoint_left.mpr fun u hu1 hu3 => (mem_sdiff.mp hu1).2 (mem_sdiff.mp hu3).1
  · exact disjoint_left.mpr fun u hu2 hu3 => (mem_sdiff.mp hu3).2 hu2
  · ext u
    simp only [hU1, hU3, mem_union, mem_sdiff]
    constructor
    · rintro ((⟨h, -⟩ | h) | ⟨h, -⟩)
      · exact h
      · exact hDUi (hU2 h)
      · exact hDUi h
    · intro h
      by_cases hd : u ∈ D
      · by_cases h2 : u ∈ U2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨hd, h2⟩
      · exact Or.inl (Or.inl ⟨h, hd⟩)
  · exact disjoint_left.mpr fun j hj1 hj2 => (mem_sdiff.mp (mem_sdiff.mp hj1).1).2 hj2
  · exact disjoint_left.mpr fun j hj1 hj3 => (mem_sdiff.mp hj1).2 hj3
  · exact disjoint_left.mpr fun j hj2 hj3 => (mem_sdiff.mp (hE3sub hj3)).2 hj2
  · ext j
    simp only [hE1, mem_union, mem_sdiff]
    constructor
    · rintro ((⟨⟨h, -⟩, -⟩ | h) | h)
      · exact h
      · exact hE2 h
      · exact (mem_sdiff.mp (hE3sub h)).1
    · intro h
      by_cases h2 : j ∈ E2
      · exact Or.inl (Or.inr h2)
      · by_cases h3 : j ∈ E3
        · exact Or.inr h3
        · exact Or.inl (Or.inl ⟨⟨h, h2⟩, h3⟩)
  · have h2 : 2 * U3.card ≤ ∑ u ∈ U3, (E3.filter fun j => j ∈ T u).card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun u hu => ?_
      have := hdirty u hu
      rw [← hinter u hu] at this
      rwa [filter_mem_eq_inter, inter_comm]
    have h3 : ∑ j ∈ E3, (U3.filter fun u => j ∈ T u).card ≤ 2 * E3.card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun j hj => ?_
      have hjL : j ∈ L2 := (mem_sdiff.mp (hE3sub hj)).1
      exact (card_le_card (filter_subset_filter _ ((sdiff_subset).trans hDUi))).trans (hT j hjL)
    have h4 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U3) (t := E3)
      (r := fun u j => j ∈ T u)
    simp only [bipartiteAbove, bipartiteBelow] at h4
    omega
  · intro u hu
    rcases mem_union.mp hu with hu1 | hu2
    · have hnot : ¬ (T u ∩ L2).Nonempty := fun hne =>
        (mem_sdiff.mp hu1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu1).1, hne⟩)
      rw [not_nonempty_iff_eq_empty] at hnot
      refine subset_empty.mp fun j hj => ?_
      obtain ⟨hjT, hjE⟩ := mem_inter.mp hj
      have hjL : j ∈ L2 := by
        rcases mem_union.mp hjE with h | h
        · exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
        · exact (mem_sdiff.mp (hE3sub h)).1
      rw [← hnot]
      exact mem_inter.mpr ⟨hjT, hjL⟩
    · have := hclean u hu2
      refine subset_empty.mp fun j hj => ?_
      obtain ⟨hjT, hjE⟩ := mem_inter.mp hj
      have hjL : j ∈ L2 \ E2 := by
        rcases mem_union.mp hjE with h | h
        · exact (mem_sdiff.mp h).1
        · exact hE3sub h
      rw [← this]
      exact mem_inter.mpr ⟨hjT, hjL⟩
  · intro u hu
    rw [hinter u hu]
    exact hdirty u hu

end SetFamily
