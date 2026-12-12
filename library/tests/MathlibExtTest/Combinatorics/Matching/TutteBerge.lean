/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matching.TutteBerge

open SimpleGraph MathlibExt.Combinatorics.Matching MathlibExt.GraphTheory.TutteDeficiencyWanted

-- A single edge of a triangle leaves one vertex uncovered.
example : tutteDeficiency (⊤ : SimpleGraph (Fin 3)) = 1 := by
  have h : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  apply (tutte_berge_formula _).2.2.2.mp
  refine ⟨_, Subgraph.IsMatching.subgraphOfAdj h, ?_⟩
  rw [subgraphOfAdj_verts]
  have hc : ({(0 : Fin 3), 1} : Set (Fin 3))ᶜ = {2} := by
    ext x
    change ¬(x = 0 ∨ x = 1) ↔ x = 2
    omega
  rw [hc, Set.ncard_singleton]

-- With four isolated vertices no maximum matching covers a vertex, so the deficiency is four.
example : tutteDeficiency (⊥ : SimpleGraph (Fin 4)) = 4 := by
  obtain ⟨M, hM⟩ := exists_maximum_matching (⊥ : SimpleGraph (Fin 4))
  have hm : M.verts = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨y, hxy, _⟩ := hM.1 hx
    exact M.adj_sub hxy
  have he := (tutte_berge_formula _).2.2.1 M hM
  simpa [hm, Nat.card_fin] using he.symm
