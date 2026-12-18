/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-! # The spanning tree polytope of an edge-indexed multigraph

Edges within a vertex set, coordinate sums over edge sets, indexed spanning trees and the
spanning tree polytope of a finite edge-indexed multigraph. Parallel edges keep distinct
identities. Edmonds' theorem that the polytope is the convex hull of the spanning-tree
indicator vectors is stated, with its proof deferred, in
`WantedExt.ComputerScience.SpanningTreePolytopeWanted`.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph.EdgeIndexedMultigraph

/-- The edge identities whose endpoints both belong to `S`. -/
def edgesWithin {V E : Type*} (G : EdgeIndexedMultigraph V E) (S : Set V) : Set E :=
  {e | ∀ v, G.Inc v e → v ∈ S}

/-- The sum of the coordinates of `z` over the finite edge set `F`. -/
noncomputable def edgeSum {E : Type*} [Fintype E] (z : E → ℝ) (F : Set E) : ℝ := by
  classical
  exact ∑ e ∈ F.toFinset, z e

/-- An indexed spanning tree has distinct endpoint pairs, forms a tree on all vertices,
and has exactly one fewer edge than vertices. -/
def IsSpanningTree {V E : Type*} [Fintype V] (G : EdgeIndexedMultigraph V E)
    (T : Set E) : Prop :=
  Set.InjOn G.ends T ∧ (fromEdgeSet (G.ends '' T)).IsTree ∧
    T.ncard = Fintype.card V - 1

/-- Nonnegative edge vectors of total weight `|V| - 1`, with weight at most `|S| - 1`
on the edges inside each nonempty proper vertex set `S`. -/
noncomputable def spanningTreePolytope {V E : Type*} [Fintype V] [Fintype E]
    (G : EdgeIndexedMultigraph V E) : Set (E → ℝ) :=
  {z | (∀ e, 0 ≤ z e) ∧ edgeSum z Set.univ = (Fintype.card V : ℝ) - 1 ∧
    ∀ S : Set V, S.Nonempty → S ⊂ Set.univ →
      edgeSum z (G.edgesWithin S) ≤ (S.ncard : ℝ) - 1}

end SimpleGraph.EdgeIndexedMultigraph
