/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.VistalSubdivision

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
open WantedExt.Biology.VistalSubdivisionWanted

-- A source with no positive lengths admits the empty support on every orthant.
example (n : ℕ) (E : Finset (Split n)) :
    IsPositiveSupport (n := n) ⟨0, by simp⟩ E (k := 0) Fin.elim0 Fin.elim0 := by
  simp [IsPositiveSupport]

-- Coverage includes the star tree even for zero leaves beyond the distinguished leaf.
example (T : TreeSpace 0) : ∃ C ∈ vistalCells T, (0 : Coordinates 0) ∈ C := by
  rw [← Set.mem_sUnion, ((vistal_polyhedral_subdivision 0).1 T).2.2.1]
  exact ⟨⟨0, by simp⟩, by ext; simp [square]⟩

-- With no sources there are only the empty face and the natural orthants.
example (n : ℕ) (C : Set (Coordinates n)) :
    C ∈ multivistalCells (n := n) (r := 0) Fin.elim0 ↔
      C = ∅ ∨ ∃ E, IsOrthant E ∧ C = orthant E := by
  simp [multivistalCells]

-- Every common refinement still has the two-sided exposed-intersection property.
example {n : ℕ} (T : Fin 2 → TreeSpace n) {C D : Set (Coordinates n)}
    (hC : C ∈ multivistalCells T) (hD : D ∈ multivistalCells T) :
    IsExposed ℝ C (C ∩ D) ∧ IsExposed ℝ D (C ∩ D) :=
  ((vistal_polyhedral_subdivision n).2 2 T).2.2.2.2.1 C hC D hD
