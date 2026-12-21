/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.GallaiMilgram

open MathlibExt.Combinatorics.Digraph.PathCoverWanted

-- A directed three-cycle is neither acyclic nor transitive; it needs exactly one path.
private def triangle : Digraph (Fin 3) := ⟨fun x y ↦ y = x + 1⟩

example : minPathCoverSize triangle = 1 := by
  have htop : triangle.toSimpleGraphInclusive = ⊤ := by
    ext i j
    change (i ≠ j ∧ (j = i + 1 ∨ i = j + 1)) ↔ i ≠ j
    decide +revert
  have hu := triangle.minPathCoverSize_le_indepNum
  rw [htop, ← SimpleGraph.cliqueNum_compl, compl_top, SimpleGraph.cliqueNum_bot] at hu
  obtain ⟨P, hP, he⟩ := exists_isPathCover_card_eq_minPathCoverSize triangle
  obtain ⟨p, hp, _⟩ := hP.2.2 0
  have hpos := Finset.card_pos.mpr (show P.Nonempty from ⟨p, hp⟩)
  omega

-- The representative set meets each block exactly once, not just at least once.
example {V : Type*} [Finite V] (D : Digraph V) :
    ∃ P : Finset (Finset V), IsPathCover D P ∧ ∃ A : Set V,
      D.toSimpleGraphInclusive.IsIndepSet A ∧ ∀ p ∈ P, ∃! v, v ∈ p ∧ v ∈ A := by
  obtain ⟨P, hP, f, hf, hi⟩ := D.exists_pathCover_independent_representatives
  refine ⟨P, hP, Set.range f, hi, ?_⟩
  intro p hp
  let i : P := ⟨p, hp⟩
  refine ⟨f i, ⟨hf i, i, rfl⟩, ?_⟩
  rintro _ ⟨hv, j, rfl⟩
  by_cases h : i = j
  · exact congrArg f h.symm
  · exact (Finset.disjoint_left.mp (hP.2.1 p hp j j.property (fun he ↦ h (Subtype.ext he)))
      hv (hf j)).elim
