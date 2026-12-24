/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.SimpleGraph.Domination

/-!
# Domination across graph layers

Vertex names are shared, but a layer may omit a vertex. In particular, an absent vertex is not
an isolated vertex that would have to be selected. An indexed family permits repeated layers.

The model follows the ATLAS roadmap, *Size bounds and hardness of minimum dominating sets for
multilayer networks*, Definitions.
-/

@[expose] public section

namespace SimpleGraph

/-- A layer has a finite set of active vertices drawn from a common type of labels and an
undirected simple graph on exactly those vertices. -/
structure Layer (V : Type*) where
  vertices : Finset V
  graph : SimpleGraph vertices

variable {V : Type*} {ι : Type*}

/-- A multilayer dominating set consists of labels occurring in the network. In every layer,
the selected labels active there must dominate that layer's graph: each vertex is selected or
has a selected neighbour there. -/
def IsMultilayerDominating (L : ι → Layer V) (U : Finset V) : Prop :=
  (∀ v ∈ U, ∃ i, v ∈ (L i).vertices) ∧
    ∀ i, (L i).graph.IsDominating {v | v.val ∈ U}

/-- The multilayer domination number of a finite family of layers is the least cardinality of
a multilayer dominating set. Selecting the union of the vertex sets is always feasible. -/
noncomputable def multilayerDominationNumber [Finite ι] (L : ι → Layer V) : ℕ :=
  sInf {k : ℕ | ∃ U : Finset V, U.card = k ∧ IsMultilayerDominating L U}

/-- A finite graph is a disjoint union of cycles and at most one star. The optional star
occupies a set closed under adjacency and may have just its centre. Every vertex outside it
has degree two, so the remaining components are cycles. -/
def IsCyclesAndAtMostOneStar [Finite V] (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, (S = ∅ ∨ ∃ c : S, G.induce S = starGraph c) ∧
    (∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) ∧
    ∀ x ∉ S, (G.neighborSet x).ncard = 2

end SimpleGraph
