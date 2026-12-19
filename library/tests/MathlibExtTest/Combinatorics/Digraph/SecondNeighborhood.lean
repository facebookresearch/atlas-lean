/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.SecondNeighborhood

@[expose] public section

/-- The empty digraph on three vertices is oriented: it has no arcs. -/
example : Digraph.SecondNeighborhood.IsOriented (⟨fun _ _ => False⟩ : Digraph (Fin 3)) :=
  fun _ _ h => h.elim

/-- The empty digraph has no out-neighbours. -/
example : Digraph.SecondNeighborhood.outNeighborhood (⟨fun _ _ => False⟩ : Digraph (Fin 3)) 0 = ∅ := by
  ext w
  simp [Digraph.SecondNeighborhood.outNeighborhood]

/-- The empty digraph has no second out-neighbours. -/
example : Digraph.SecondNeighborhood.secondOutNeighborhood (⟨fun _ _ => False⟩ : Digraph (Fin 3)) 0 = ∅ := by
  ext w
  simp [Digraph.SecondNeighborhood.secondOutNeighborhood]

/-- The out-degree of the empty digraph is zero. -/
example : Digraph.SecondNeighborhood.outDegree (⟨fun _ _ => False⟩ : Digraph (Fin 3)) 0 = 0 := by
  simp [Digraph.SecondNeighborhood.outDegree, Digraph.SecondNeighborhood.outNeighborhood]

/-- The second out-degree of the empty digraph is zero. -/
example : Digraph.SecondNeighborhood.secondOutDegree (⟨fun _ _ => False⟩ : Digraph (Fin 3)) 0 = 0 := by
  simp [Digraph.SecondNeighborhood.secondOutDegree, Digraph.SecondNeighborhood.secondOutNeighborhood]

/-- Membership in an out-neighbourhood is adjacency. -/
example (G : Digraph (Fin 3)) (v w : Fin 3) :
    w ∈ Digraph.SecondNeighborhood.outNeighborhood G v ↔ G.Adj v w :=
  Digraph.SecondNeighborhood.mem_outNeighborhood G v w

/-- Membership in a second out-neighbourhood is a two-step path with no shortcut. -/
example (G : Digraph (Fin 3)) (v w : Fin 3) :
    w ∈ Digraph.SecondNeighborhood.secondOutNeighborhood G v ↔
      (∃ u : Fin 3, G.Adj v u ∧ G.Adj u w) ∧ w ≠ v ∧ ¬ G.Adj v w :=
  Digraph.SecondNeighborhood.mem_secondOutNeighborhood G v w
