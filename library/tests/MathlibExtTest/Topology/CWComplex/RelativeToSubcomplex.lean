/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.RelativeToSubcomplex

/-!
# Tests for taking a CW complex relative to a subcomplex
-/

open Set Topology
open Topology.RelCWComplex

namespace MathlibExtTest.RelativeToSubcomplex

noncomputable section

private abbrev U := (univ : Set (Fin 3))
private abbrev vertex (x : Fin 3) : cell U 0 := (⟨x, trivial⟩ : U)

private theorem chart_vertex (x : Fin 3) : openCell 0 (vertex x) = {x} := by
  rw [openCell_zero_eq_singleton]; rfl

private def select (s : Set (Fin 3)) : Subcomplex U where
  carrier := s
  I n := {j | openCell n j ⊆ s}
  closed' := isClosed_discrete _
  union' := by
    rw [empty_union]; ext x; simp only [mem_iUnion]; constructor
    · rintro ⟨_, j, h⟩; exact j.2 h
    · intro h
      refine ⟨0, ⟨vertex x, ?_⟩, (chart_vertex x) ▸ mem_singleton x⟩
      change openCell 0 (vertex x) ⊆ s
      rw [chart_vertex, singleton_subset_iff]; exact h

private abbrev A := select {0}
private abbrev B := select {0, 1}
private theorem hAB : A ≤ B := fun _ hx ↦ Or.inl (mem_singleton_iff.mp hx)
private theorem outside {x : Fin 3} (h : x ≠ 0) : vertex x ∉ A.I 0 := by
  change ¬ openCell 0 (vertex x) ⊆ {0}; rwa [chart_vertex, singleton_subset_iff]

-- Enlarging the empty base to one vertex leaves precisely the other two vertices, with
-- their old characteristic maps. The old zero-skeleton is not contained in the new base.
example : ∃ i j : A.relativeTo.cell 0, i ≠ j ∧ A.relativeTo.map 0 i 0 = 1 ∧
    A.relativeTo.map 0 j 0 = 2 ∧ ¬ (skeletonLT U 1 : Set (Fin 3)) ⊆ A := by
  let i : A.relativeTo.cell 0 := ⟨vertex 1, outside (by decide)⟩
  let j : A.relativeTo.cell 0 := ⟨vertex 2, outside (by decide)⟩
  refine ⟨i, j, ?_, rfl, rfl, ?_⟩
  · intro h; exact (by decide : (1 : Fin 3) ≠ 2) (congrArg (fun z ↦ A.relativeTo.map 0 z 0) h)
  · intro h; exact ((A.relativeTo_noCellsBelow_iff 1).mpr h 0 (by simp)).false i

-- The relative subcomplex corresponding to {0,1} has the same points. Of the surviving
-- ambient labels it contains the label 1, but does not contain the label 2.
example : let E := A.relativeTo_orderIso (⟨B, hAB⟩ : Ici A)
    (E : Set (Fin 3)) = {0, 1} ∧
    (⟨vertex 1, outside (by decide)⟩ : A.relativeTo.cell 0) ∈
      @Subcomplex.I _ _ U A A.relativeTo E 0 ∧
    (⟨vertex 2, outside (by decide)⟩ : A.relativeTo.cell 0) ∉
      @Subcomplex.I _ _ U A A.relativeTo E 0 := by
  intro E
  refine ⟨A.relativeTo_orderIso_carrier ⟨B, hAB⟩, ?_, ?_⟩
  · apply (A.mem_relativeTo_orderIso ⟨B, hAB⟩ 0 _).mpr
    change openCell 0 (vertex 1) ⊆ {0, 1}; rw [chart_vertex, singleton_subset_iff]; decide
  · rw [A.mem_relativeTo_orderIso]; change ¬ openCell 0 (vertex 2) ⊆ {0, 1}
    rw [chart_vertex, singleton_subset_iff]; decide

-- Rebasing at the 2-skeleton removes all relative cells of dimensions 0, 1 and 2,
-- but each original 3-cell still has its original characteristic map.
example {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
    (j : cell C 3) : let A := skeleton C 2
    (∀ m : ℕ, m ≤ 2 → IsEmpty (A.relativeTo.cell m)) ∧
      ∃ i : A.relativeTo.cell 3, A.relativeTo.map 3 i = map 3 j := by
  intro A
  constructor
  · intro m hm
    have h := (A.relativeTo_noCellsBelow_iff 3).mpr (show (skeletonLT C 3 : Set X) ⊆ A by
      exact le_rfl)
    exact h m (by exact_mod_cast Nat.lt_succ_iff.mpr hm)
  · have hj : j ∉ A.I 3 := by norm_num [A, skeleton, skeletonLT_I]
    exact ⟨⟨j, hj⟩, rfl⟩

-- Even when A has high-dimensional cells, stage zero of the new structure is all of A.
example {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
    (A : Subcomplex C) : (@skeletonLT X _ _ C A A.relativeTo 0 : Set X) = A := by
  rw [A.relativeTo_skeletonLT, skeletonLT_zero_eq_base, union_eq_left.mpr A.base_subset]

end

end MathlibExtTest.RelativeToSubcomplex
