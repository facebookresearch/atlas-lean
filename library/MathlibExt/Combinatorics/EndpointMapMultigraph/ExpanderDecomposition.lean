/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph
public import Mathlib.Order.Partition.Finpartition

/-!
# Expander decompositions

A `(φ, ε)`-expander decomposition of a finite multigraph `G` partitions its vertices into parts
whose induced graphs have conductance at least `φ`, while the cut sizes of the parts sum to at
most `ε` times the number of edges of `G`. It is strong when the degree-preserving induced graph
on every part also has conductance at least `φ`. Conductance, induced graphs, degree-preserving
induced graphs and cut sizes are those of
`MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph`.
-/

public section

namespace EndpointMapMultigraph.FiniteMultigraph

open Finset

/-- **(φ, ε)-expander decompositions.** A partition `P` of the vertices of `G` is a
`(φ, ε)`-expander decomposition of `G` when `0 < φ ≤ 1`, `0 ≤ ε`, the induced graph
`G.induce X` on every part `X` has conductance at least `φ`, and the cut sizes `G.cutSize X` of
the parts sum to at most `ε` times the number of edges of `G`.

Source: [T. Saranurak and D. Wang, *Expander Decomposition and Pruning: Faster, Stronger, and
Simpler*][saranurak2019expander] (not read; unverified). -/
def IsExpanderDecomposition (G : FiniteMultigraph) (φ ε : ℝ)
    (P : Finpartition (univ : Finset G.Vertex)) : Prop :=
  0 < φ ∧ φ ≤ 1 ∧ 0 ≤ ε ∧ (∀ X ∈ P.parts, φ ≤ (G.induce X).conductance) ∧
    ∑ X ∈ P.parts, (G.cutSize X : ℝ) ≤ ε * Fintype.card G.Edge

/-- **Strong (φ, ε)-expander decompositions.** A partition `P` of the vertices of `G` is a strong
`(φ, ε)`-expander decomposition of `G` when it is a `(φ, ε)`-expander decomposition of `G` and
the degree-preserving induced graph `G.degreePreservingInduce X` on every part `X` also has
conductance at least `φ`.

Source: [T. Saranurak and D. Wang, *Expander Decomposition and Pruning: Faster, Stronger, and
Simpler*][saranurak2019expander] (not read; unverified). -/
def IsStrongExpanderDecomposition (G : FiniteMultigraph) (φ ε : ℝ)
    (P : Finpartition (univ : Finset G.Vertex)) : Prop :=
  G.IsExpanderDecomposition φ ε P ∧ ∀ X ∈ P.parts, φ ≤ (G.degreePreservingInduce X).conductance

end EndpointMapMultigraph.FiniteMultigraph
