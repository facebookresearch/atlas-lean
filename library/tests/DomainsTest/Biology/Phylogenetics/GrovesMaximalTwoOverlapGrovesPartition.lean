/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.GrovesMaximalTwoOverlapGrovesPartition

/-!
# Tests for the partition of a database into maximal 2-overlap groves

The main example is a database whose 2-overlap graph has two components, a path on three taxon sets
and an isolated taxon set. The empty database and three general corollaries follow.
-/

namespace DomainsTest.Biology.Phylogenetics.GrovesMaximalTwoOverlapGrovesPartition

open Domains.Biology.Phylogenetics.Groves

/-- Three taxon sets, consecutive ones sharing two taxa. The first and the last share only `3`. -/
private def chain : Finset (Finset ℕ) := {{1, 2, 3}, {2, 3, 4}, {3, 4, 5}}

/-- The chain together with `{1,6,7}`, which shares only the taxon `1` with `{1,2,3}`. -/
private def database : Finset (Finset ℕ) := insert {1, 6, 7} chain

private lemma not_adj_isolated (Y : database) :
    ¬ (twoOverlapGraph database).Adj ⟨{1, 6, 7}, by decide⟩ Y := by
  rw [twoOverlapGraph_adj]
  revert Y
  decide

private lemma eq_of_reachable_isolated {Y : database}
    (h : (twoOverlapGraph database).Reachable ⟨{1, 6, 7}, by decide⟩ Y) :
    Y = ⟨{1, 6, 7}, by decide⟩ := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons hadj _ => exact (not_adj_isolated _ hadj).elim

private lemma reachable_chain (Y : database) (hY : Y.val ∈ chain) :
    (twoOverlapGraph database).Reachable Y ⟨{2, 3, 4}, by decide⟩ := by
  by_cases h : Y = ⟨{2, 3, 4}, by decide⟩
  · rw [h]
  · refine SimpleGraph.Adj.reachable (twoOverlapGraph_adj.mpr ⟨h, ?_⟩)
    revert Y
    decide

/-- The first block is held together only through `{2,3,4}`. The second is a singleton component:
one common taxon does not join `{1,6,7}` to the first block. -/
private lemma isMaximalGrove_database_iff (S : Finset (Finset ℕ)) :
    IsMaximalGrove IsTwoOverlapGrove database S ↔ S = chain ∨ S = {{1, 6, 7}} := by
  obtain ⟨π, hmax, hcomp⟩ := maximalTwoOverlapGroves_partition database
  have hchain : chain ∈ π.parts := by
    refine (hcomp chain).mpr
      ⟨(twoOverlapGraph database).connectedComponentMk ⟨{2, 3, 4}, by decide⟩, ?_⟩
    ext X
    constructor
    · intro hX
      have hXD : X ∈ database := Finset.mem_insert_of_mem hX
      exact ⟨⟨X, hXD⟩, SimpleGraph.ConnectedComponent.sound (reachable_chain ⟨X, hXD⟩ hX), rfl⟩
    · rintro ⟨Y, hY, rfl⟩
      refine (Finset.mem_insert.mp Y.2).resolve_left fun h => ?_
      obtain rfl : Y = ⟨{1, 6, 7}, by decide⟩ := Subtype.ext h
      exact absurd (eq_of_reachable_isolated (SimpleGraph.ConnectedComponent.exact hY)) (by decide)
  have hsingle : {{1, 6, 7}} ∈ π.parts := by
    refine (hcomp _).mpr
      ⟨(twoOverlapGraph database).connectedComponentMk ⟨{1, 6, 7}, by decide⟩, ?_⟩
    ext X
    constructor
    · intro hX
      exact ⟨⟨{1, 6, 7}, by decide⟩, rfl, (Finset.mem_singleton.mp hX).symm⟩
    · rintro ⟨Y, hY, rfl⟩
      have h := eq_of_reachable_isolated (SimpleGraph.ConnectedComponent.exact hY).symm
      exact Finset.mem_singleton.mpr (congrArg Subtype.val h)
  rw [← hmax]
  constructor
  · intro hS
    obtain ⟨X, hX⟩ := π.nonempty_of_mem_parts hS
    rcases Finset.mem_insert.mp (π.le hS hX) with rfl | hXc
    · exact .inr (π.eq_of_mem_parts hS hsingle hX (Finset.mem_singleton_self _))
    · exact .inl (π.eq_of_mem_parts hS hchain hX hXc)
  · rintro (rfl | rfl)
    exacts [hchain, hsingle]

-- Two consecutive members of the chain overlap in two taxa, but do not form a maximal grove.
example : ¬ IsMaximalGrove IsTwoOverlapGrove database {{1, 2, 3}, {2, 3, 4}} := by
  rw [isMaximalGrove_database_iff]
  decide

-- The whole database is not a 2-overlap grove, so it is not a block either.
example : ¬ IsMaximalGrove IsTwoOverlapGrove database database := by
  rw [isMaximalGrove_database_iff]
  decide

-- The partition of this database has exactly two blocks.
example : ∃ π : Finpartition database, π.parts = {chain, {{1, 6, 7}}} := by
  obtain ⟨π, hmax, -⟩ := maximalTwoOverlapGroves_partition database
  refine ⟨π, Finset.ext fun S => ?_⟩
  rw [hmax, isMaximalGrove_database_iff, Finset.mem_insert, Finset.mem_singleton]

-- The empty database has the empty partition: no family, not even the empty one, is a block.
example : ∃ π : Finpartition (∅ : Finset (Finset ℕ)), π.parts = ∅ ∧
    ∀ S, ¬ IsMaximalGrove IsTwoOverlapGrove (∅ : Finset (Finset ℕ)) S := by
  obtain ⟨π, hmax, -⟩ := maximalTwoOverlapGroves_partition (∅ : Finset (Finset ℕ))
  have hparts : π.parts = ∅ := π.parts_eq_empty_iff.mpr rfl
  exact ⟨π, hparts, fun S hS => Finset.notMem_empty S (hparts ▸ (hmax S).mpr hS)⟩

section

variable {α : Type*} [DecidableEq α]

-- The blocks are nonempty, so `MaximalGrovesPartition` holds for 2-overlap groves.
example : MaximalGrovesPartition (IsTwoOverlapGrove (α := α)) := by
  refine maximalGrovesPartition_iff.mpr fun D => ?_
  obtain ⟨π, hmax, -⟩ := maximalTwoOverlapGroves_partition D
  refine ⟨π, fun S => ?_⟩
  rw [← hmax S]
  exact ⟨fun hS => ⟨π.nonempty_of_mem_parts hS, hS⟩, fun h => h.2⟩

-- Distinct maximal 2-overlap groves share no taxon set.
example : MaximalGrovesDisjoint (IsTwoOverlapGrove (α := α)) := by
  refine maximalGrovesDisjoint_iff.mpr fun D A B hA hB hne => ?_
  obtain ⟨π, hmax, -⟩ := maximalTwoOverlapGroves_partition D
  exact π.disjoint ((hmax A).mpr hA) ((hmax B).mpr hB) hne

-- Members with two common taxa lie in the same maximal 2-overlap grove.
example {D S : Finset (Finset α)} (hS : IsMaximalGrove IsTwoOverlapGrove D S) {X Y : Finset α}
    (hX : X ∈ S) (hY : Y ∈ D) (h : 2 ≤ (X ∩ Y).card) : Y ∈ S := by
  by_cases hXY : X = Y
  · exact hXY ▸ hX
  obtain ⟨π, hmax, hcomp⟩ := maximalTwoOverlapGroves_partition D
  obtain ⟨C, hC⟩ := (hcomp S).mp ((hmax S).mpr hS)
  obtain ⟨X, hXC, rfl⟩ := hC.subset hX
  have hadj : (twoOverlapGraph D).Adj X ⟨Y, hY⟩ :=
    twoOverlapGraph_adj.mpr ⟨fun hEq => hXY (congrArg Subtype.val hEq), h⟩
  exact hC.superset ⟨⟨Y, hY⟩, C.mem_supp_of_adj_mem_supp hXC hadj, rfl⟩

end

end DomainsTest.Biology.Phylogenetics.GrovesMaximalTwoOverlapGrovesPartition
