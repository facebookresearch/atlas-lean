/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.SubcomplexLattice

/-!
# Tests for subcomplex carriers, unions and intersections
-/

open Set Topology
open RelCWComplex.Subcomplex

namespace MathlibExtTest.SubcomplexLattice

-- Closedness alone is not enough: if a singleton contains one interior point but not another
-- of the same cell, it is not the carrier of any subcomplex.
example {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {n : ℕ}
    (j : RelCWComplex.cell (univ : Set X) n) {x y : X} (hx : x ∈ CWComplex.openCell n j)
    (hy : y ∈ CWComplex.openCell n j) (hne : y ≠ x) :
    IsClosed ({x} : Set X) ∧ ¬ ∃ E : CWComplex.Subcomplex (univ : Set X), (E : Set X) = {x} := by
  refine ⟨isClosed_singleton, ?_⟩
  rintro ⟨E, hE⟩
  have hu : ∃! F : CWComplex.Subcomplex (univ : Set X), (F : Set X) = {x} :=
    ⟨E, hE, fun F hF ↦ SetLike.coe_injective (hF.trans hE.symm)⟩
  exact hne (((CWComplex.existsUnique_subcomplex_iff _).mp hu).2 n j ⟨x, rfl, hx⟩ hy)

-- Every singleton vertex in a discrete CW space gives a subcomplex using the carrier criterion.
private theorem single_vertex (x : ℕ) :
    ∃! E : CWComplex.Subcomplex (univ : Set ℕ), (E : Set ℕ) = {x} := by
  apply (CWComplex.existsUnique_subcomplex_iff _).mpr
  refine ⟨isClosed_singleton, ?_⟩
  intro n j h
  cases n with
  | zero =>
    rw [CWComplex.openCell_zero_eq_singleton] at h ⊢
    obtain ⟨z, hz, h'⟩ := h
    exact singleton_subset_iff.mpr ((mem_singleton_iff.mp h') ▸ hz)
  | succ n => exact (j : PEmpty).elim

-- An infinite join is the actual set union: the join of all individual vertices of ℕ is top.
example : (⨆ x : ℕ, (single_vertex x).choose) = (⊤ : CWComplex.Subcomplex (univ : Set ℕ)) := by
  apply SetLike.coe_injective
  rw [coe_iSup, coe_top]
  simp only [fun x : ℕ ↦ (single_vertex x).choose_spec.1, empty_union]
  exact iUnion_of_singleton _

-- Empty operations must be relative: when the ambient space is larger and the base is not
-- empty, the empty join gives the base and the empty meet gives C (not univ).
example {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
    (hd : D.Nonempty) (hc : C ≠ univ) :
    (↑(⨆ i : Empty, (i.elim : RelCWComplex.Subcomplex C)) : Set X).Nonempty ∧
      (↑(⨅ i : Empty, (i.elim : RelCWComplex.Subcomplex C)) : Set X) ≠ univ := by
  simpa using And.intro hd hc

-- A finite union has finitely many added cells even when the base is an infinite space.
example {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
    (E F : RelCWComplex.Subcomplex C) (hE : RelCWComplex.Finite (E : Set X))
    (hF : RelCWComplex.Finite (F : Set X)) : RelCWComplex.Finite (↑(E ⊔ F) : Set X) := by
  rw [← sSup_pair]
  apply finite_sSup (toFinite _) _
  intro B hB; rcases hB with rfl | hB
  · exact hE
  · exact (mem_singleton_iff.mp hB) ▸ hF

end MathlibExtTest.SubcomplexLattice
