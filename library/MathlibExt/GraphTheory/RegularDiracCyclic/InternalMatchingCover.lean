/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import MathlibExt.GraphTheory.RegularDiracCyclic.BalancedCut
import Mathlib.Tactic.Linarith

/-!
# Internal matchings and covers

A largest family of disjoint internal pairs covers every internal edge. Restricting a family
to a smaller vertex set costs at most one pair per deleted vertex.
-/

open Finset
namespace SimpleGraph
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- The vertices covered by a maximal family of disjoint internal edges cover every internal
edge, and there are twice as many covered vertices as edges. -/
public theorem exists_covering_pair_family (A : Finset V) : ∃ F : Finset (Finset V),
    (F : Set (Finset V)).PairwiseDisjoint id ∧
    (∀ E ∈ F, E ⊆ A ∧ ∃ x y, G.Adj x y ∧ E = {x, y}) ∧
    (F.biUnion id).card = 2 * F.card ∧ G.IsIndepSet ((A \ F.biUnion id : Finset V) : Set V) := by
  classical
  let good (F : Finset (Finset V)) := (F : Set (Finset V)).PairwiseDisjoint id ∧
    ∀ E ∈ F, E ⊆ A ∧ ∃ x y, G.Adj x y ∧ E = {x, y}
  let D := A.powerset.powerset.filter good
  have hg (F) : F ∈ D ↔ good F := by
    refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨?_, h⟩⟩
    exact mem_powerset.mpr fun E he ↦ mem_powerset.mpr (h.2 E he).1
  have he : good ∅ := by simp [good]
  obtain ⟨F, hF, best⟩ := exists_max_image D Finset.card ⟨∅, (hg _).mpr he⟩
  obtain ⟨hd, hp⟩ := (hg _).mp hF
  refine ⟨F, hd, hp, ?_, ?_⟩
  · rw [card_biUnion hd]
    have hc (E) (hE : E ∈ F) : (id E).card = 2 := by
      obtain ⟨_, x, y, hxy, rfl⟩ := hp E hE
      simp [hxy.ne]
    rw [sum_congr rfl hc]
    simp [mul_comm]
  · intro x hx y hy hne hxy
    obtain ⟨hxA, hxF⟩ := mem_sdiff.mp hx
    obtain ⟨hyA, hyF⟩ := mem_sdiff.mp hy
    let E : Finset V := {x, y}
    have hE : E ∉ F := fun h ↦ hxF (mem_biUnion.mpr ⟨E, h, by simp [E]⟩)
    have sep {T} (ht : T ∈ F) : Disjoint E T := by
      apply Finset.disjoint_left.mpr
      intro z hz hzt
      have hu : z ∈ F.biUnion id := mem_biUnion.mpr ⟨T, ht, hzt⟩
      rcases mem_insert.mp hz with rfl | h
      · exact hxF hu
      · obtain rfl := mem_singleton.mp h
        exact hyF hu
    have hg' : good (insert E F) := by
      constructor
      · intro P hP Q hQ hPQ
        rcases mem_insert.mp hP with rfl | hp <;> rcases mem_insert.mp hQ with rfl | hq
        · exact (hPQ rfl).elim
        · exact sep hq
        · exact (sep hp).symm
        · exact hd hp hq hPQ
      · intro T ht
        rcases mem_insert.mp ht with rfl | h
        · exact ⟨insert_subset hxA (singleton_subset_iff.mpr hyA), x, y, hxy, rfl⟩
        · exact hp T h
    have h := best (insert E F) ((hg _).mpr hg')
    rw [card_insert_of_notMem hE] at h
    omega

/-- Discarding edges not contained in `B` from disjoint sets in `R` loses at most one edge per
vertex in `R` outside `B`. -/
public theorem card_lost_disjoint_sets (F : Finset (Finset V)) (R B : Finset V)
    (hd : (F : Set (Finset V)).PairwiseDisjoint id) (hR : ∀ E ∈ F, E ⊆ R) :
    F.card ≤ (F.filter (· ⊆ B)).card + (R \ B).card := by
  classical
  let D := F.filter (fun E ↦ ¬E ⊆ B)
  have pos (E) (hE : E ∈ D) : 1 ≤ (E \ B).card :=
    card_pos.mpr (sdiff_nonempty.mpr (mem_filter.mp hE).2)
  have sep : (D : Set (Finset V)).PairwiseDisjoint (fun E ↦ E \ B) :=
    fun _ hx _ hy hne ↦ (hd (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne).mono
      sdiff_subset sdiff_subset
  have sub : D.biUnion (fun E ↦ E \ B) ⊆ R \ B := by
    intro z hz
    obtain ⟨E, hE, hz⟩ := mem_biUnion.mp hz
    exact mem_sdiff.mpr ⟨hR E (mem_filter.mp hE).1 (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
  have h := card_le_card sub
  rw [card_biUnion sep] at h
  have hpos := sum_le_sum pos
  simp only [sum_const, smul_eq_mul, mul_one] at hpos
  have htotal := card_filter_add_card_filter_not (s := F) (· ⊆ B)
  change (F.filter (· ⊆ B)).card + D.card = F.card at htotal
  omega

end SimpleGraph
