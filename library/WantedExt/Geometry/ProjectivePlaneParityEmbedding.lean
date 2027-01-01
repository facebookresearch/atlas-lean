/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Topology.Connected.Basic
public import WantedExt.Geometry.GraphEmbeddingsInTwoPlanes

/-!
# Parity embeddings in the real projective plane

A parity embedding of a finite simple graph in the real projective plane is an embedding in
which a cycle traces a one-sided closed curve exactly when it has odd length.

## Main definitions

* `WantedExt.Geometry.ProjectivePlaneParityEmbedding.ParityEmbedding`: the parity embeddings of
  a graph.
-/

@[expose] public section

namespace WantedExt.Geometry.ProjectivePlaneParityEmbedding

open WantedExt.Geometry.GraphEmbeddingsInTwoPlanes

universe u

variable {V : Type u} [Finite V] {G : SimpleGraph V}

/-- The trace in the real projective plane of the closed curve formed by a cycle `c` under an
embedding `D` of `G` in the real projective plane: the union of the traces of the arcs of the
edges of `c`. -/
def cycleTrace (D : GraphEmbeddingInTwoPlanes G true) {v : V} (c : G.Walk v v) :
    Set (Projectivization ℝ (Fin 3 → ℝ)) :=
  ⋃ (e : G.edgeSet) (_ : e.val ∈ c.edges), Set.range (D.1.2 e).val

/-- **Parity embedding in the projective plane.** A parity embedding of a finite simple graph `G`
in the real projective plane is a crossing-free topological embedding of `G` in the real
projective plane (`GraphEmbeddingInTwoPlanes G true`) in which every odd cycle traces a one-sided
simple closed curve and every even cycle traces a two-sided simple closed curve. A simple closed
curve in the real projective plane is one-sided when removing it leaves the plane connected, and
two-sided otherwise; the parity of a cycle is the parity of its length. Here a cycle is a
`SimpleGraph.Walk.IsCycle` closed walk, and the curve it traces is the union of the arcs of its
edges.

Sources: R. Fulek and J. Pach, *Thrackles: An Improved Upper Bound*, GD 2017 proceedings,
LNCS 10692 (2018), §2, p. 161, <https://doi.org/10.1007/978-3-319-73915-1_14>;
G. Cairns and Y. Nikolayevsky, *Generalized Thrackle Drawings of Non-bipartite Graphs*,
Discrete Comput. Geom. 41 (2009), Definition 1, p. 120,
<https://doi.org/10.1007/s00454-008-9095-5>. -/
def ParityEmbedding (G : SimpleGraph V) : Type u :=
  {D : GraphEmbeddingInTwoPlanes G true //
    ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      (Odd c.length ↔ IsConnected (cycleTrace D c)ᶜ)}

end WantedExt.Geometry.ProjectivePlaneParityEmbedding
