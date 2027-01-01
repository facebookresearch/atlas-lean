/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.EvenHoleFreeBisimplicialAIMCombinatoricsProblem277

/-!
# Bisimplicial vertices of even-hole-free graphs: the recorded statement

The statement is proved under its recorded name. Applied to a graph on three vertices, which is too
small to contain an even hole, it gives a vertex whose neighbourhood is the union of two disjoint
cliques.
-/

namespace MathlibExtTest.GraphTheory.EvenHoleFreeBisimplicialAIMCombinatoricsProblem277

open MathlibExt.GraphTheory.EvenHoleFreeBisimplicialAIMCombinatoricsProblem277Wanted

example : evenHoleFreeHasBisimplicialVertex := evenHoleFreeHasBisimplicialVertex_holds

example (G : SimpleGraph (Fin 3)) : ∃ v : Fin 3, ∃ C₁ C₂ : Set (Fin 3), G.IsClique C₁ ∧
    G.IsClique C₂ ∧ Disjoint C₁ C₂ ∧ G.neighborSet v = C₁ ∪ C₂ :=
  evenHoleFreeHasBisimplicialVertex_holds (Fin 3) G fun k hk ⟨f⟩ ↦ by
    have := Fintype.card_le_of_embedding f.toEmbedding
    simp only [Fintype.card_fin] at this
    omega

end MathlibExtTest.GraphTheory.EvenHoleFreeBisimplicialAIMCombinatoricsProblem277
