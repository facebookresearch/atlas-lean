/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Undirected path graphs -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs

/-- `G` is an undirected path graph: for some tree `T` on `Fin m`, each vertex `v` of `G` has
the vertex set `P v` of a path in `T`, and distinct vertices are adjacent in `G` exactly when
their paths share a vertex. -/
def IsUndirectedPathGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)), T.IsTree ∧
    ∃ P : Fin n → Finset (Fin m),
      (∀ v, ∃ (a b : Fin m) (p : T.Walk a b), p.IsPath ∧ p.support.toFinset = P v) ∧
        ∀ u v, u ≠ v → (G.Adj u v ↔ (P u ∩ P v).Nonempty)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs
