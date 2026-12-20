/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Color

/-!
# Path decompositions for PATHWIDTH and its restrictions

The graph uses an edge list on a binary vertex count. The feasibility predicate, shared by
several graph classes, imposes no class restriction itself.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev PathwidthChordalGraphsInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : PathwidthChordalGraphsInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- The bags `X 0, …, X (r - 1)` form a path decomposition of `G`: every vertex is in some bag,
both ends of every edge are in a common bag, and every vertex in bags `X t₁` and `X t₃` is in
every bag `X t₂` between them. -/
def IsPathDecomposition {n r : ℕ} (G : SimpleGraph (Fin n)) (X : Fin r → Finset (Fin n)) :
    Prop :=
  (∀ v, ∃ t, v ∈ X t) ∧ (∀ u v, G.Adj u v → ∃ t, u ∈ X t ∧ v ∈ X t) ∧
    ∀ v t₁ t₂ t₃, t₁ ≤ t₂ → t₂ ≤ t₃ → v ∈ X t₁ → v ∈ X t₃ → v ∈ X t₂

/-- The graph has pathwidth at most `K`: some path decomposition has every bag of size at most
`K + 1`. -/
def PathwidthChordalGraphsFeasible (i : PathwidthChordalGraphsInstance) : Prop :=
  ∃ r : ℕ, ∃ X : Fin r → Finset (Fin i.1), IsPathDecomposition (Graph i) X ∧
    ∀ t, (X t).card ≤ i.2.2 + 1

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
