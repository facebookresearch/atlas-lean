/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.VertexMinorClosedClassesChiBounded

open MathlibExt.GraphTheory.AreVertexMinorClosedClassesChiBoundedWanted

-- Local complementation at the middle vertex of a path on three vertices adds the edge between
-- the two ends and keeps the edges at the middle vertex.
example : IsLocalComplStep (SimpleGraph.fromRel fun i j : Fin 3 => i = 1 ∨ j = 1) ⊤ := by
  refine ⟨1, fun u w => ?_⟩
  simp only [SimpleGraph.top_adj, SimpleGraph.fromRel_adj, ne_eq]
  revert u w
  decide

-- A vertex-minor may have fewer vertices: deleting a vertex of a triangle leaves an edge.
example : IsVertexMinor (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) :=
  ⟨⊤, Relation.ReflTransGen.refl, Fin.castSucc, Fin.castSucc_injective 2, fun u v => by simp⟩

-- The graphs with at most three vertices form a proper vertex-minor-closed class, so they are
-- chi-bounded.
example : IsChiBounded fun {V : Type} [Fintype V] [DecidableEq V] (_ : SimpleGraph V) =>
    Fintype.card V ≤ 3 := by
  refine vertex_minor_chi_bounded_holds _ ?_ ⟨Fin 4, inferInstance, inferInstance, ⊥, by simp⟩
  rintro V W _ _ _ _ G hG H ⟨G', -, f, hf, -⟩
  exact (Fintype.card_le_of_injective f hf).trans hG
