/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Maximum neighbourhood orderings and dually chordal graphs
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal

/-- The ordering `σ 0, σ 1, …, σ (n - 1)` of the vertices of `G` is a maximum neighbourhood
ordering: for every position `i`, with `G_i` the subgraph induced by the vertices at positions
`≥ i`, the vertex `σ i` has a maximum neighbour `σ j` in `G_i`, i.e. `σ j` lies in the closed
neighbourhood of `σ i` in `G_i`, and for every `σ k` in that closed neighbourhood, every `σ l`
in the closed neighbourhood of `σ k` in `G_i` lies in the closed neighbourhood of `σ j` in
`G_i`. -/
def IsMaximumNeighbourhoodOrdering {n : ℕ} (G : SimpleGraph (Fin n))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, ∃ j, i ≤ j ∧ (j = i ∨ G.Adj (σ i) (σ j)) ∧
    ∀ k, i ≤ k → (k = i ∨ G.Adj (σ i) (σ k)) →
      ∀ l, i ≤ l → (l = k ∨ G.Adj (σ k) (σ l)) → (l = j ∨ G.Adj (σ j) (σ l))

/-- A graph is dually chordal if it has a maximum neighbourhood ordering. -/
def DuallyChordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ σ, IsMaximumNeighbourhoodOrdering G σ

end MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal
