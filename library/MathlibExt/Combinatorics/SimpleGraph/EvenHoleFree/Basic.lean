/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Even-hole-free graphs and bisimplicial vertices

## Main definitions

* `SimpleGraph.EvenHoleFree`: the graph has no induced cycle of even length at least four.
* `SimpleGraph.IsBisimplicial`: the neighbourhood of the vertex is the union of two cliques.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- **Even-hole-free graph.** A simple graph `G` is even-hole-free when it has no induced cycle of
even length at least four: for no `k ≥ 2` is the cycle with `2 * k` vertices an induced subgraph
of `G`. -/
def EvenHoleFree (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ¬ (cycleGraph (2 * k)).IsIndContained G

/-- **Bisimplicial vertex.** A vertex `v` of a simple graph `G` is bisimplicial when its
neighbourhood is the union of two cliques of `G`, which may be empty and need not be disjoint. -/
def IsBisimplicial (G : SimpleGraph V) (v : V) : Prop :=
  ∃ C₁ C₂ : Set V, G.IsClique C₁ ∧ G.IsClique C₂ ∧ G.neighborSet v = C₁ ∪ C₂

end SimpleGraph
