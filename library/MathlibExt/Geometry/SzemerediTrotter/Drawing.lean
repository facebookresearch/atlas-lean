/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`workspaces/graph_theory_theorem_8_2_5_szemeredi_trotter/ChallengeDeps.lean` (AutoformBench,
`facebookresearch/autoformbench`):
Copyright (c) Meta Platforms, Inc. and affiliates.
Licensed under the Creative Commons Attribution-NonCommercial 4.0 International license
(CC BY-NC 4.0, https://creativecommons.org/licenses/by-nc/4.0/); the source file names no authors.
Adapted portion: the field lines of `structure GraphDrawing` (`ind` through `crossings_spec`, 24
lines) are the benchmark's own, unchanged. The documentation, the module overview, and the rest of
this file are new.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Path

/-!
# Drawings of graphs in the plane by continuous arcs

A drawing of a finite simple graph `G` places the vertices at distinct points of `ℝ × ℝ` and each
edge as an injective continuous arc between its endpoints. An arc contains no vertex other than its
endpoints, the two orientations of an edge use the same arc, and arcs of distinct edges meet in
finitely many points.

A crossing is a point on the arcs of two distinct edges that is not a vertex, counted once for each
unordered pair of distinct edges and each such point. If three edges pass through one non-vertex
point, that point gives three crossings, one for each pair of the three edges. To record each pair
once, the vertices carry an injective numbering `ind`, and a crossing is recorded as a point
together with a pair of distinct edges, each written with its smaller endpoint first and the pair
listed in lexicographic order of its first endpoints. `GraphDrawing.numCrossings` is the number of
recorded crossings and `CrossingNumber G` is the infimum over all drawings of `G`.

## Main definitions

* `SzemerediTrotter.GraphDrawing`: a drawing of `G`.
* `SzemerediTrotter.GraphDrawing.numCrossings`: the number of crossings of a drawing.
* `SzemerediTrotter.CrossingNumber`: the minimum number of crossings over all drawings.
-/

@[expose] public section

namespace MathlibExt.Geometry.SzemerediTrotter

open Set Function

noncomputable section

variable {V : Type*} [Fintype V]

/-- A drawing of the finite simple graph `G` in the plane by continuous arcs, together with the
finite set of its crossings, where each crossing is a non-vertex point of an unordered pair of
distinct edges (see the module docstring for the bookkeeping of crossings). The field layout is
the one of the AutoformBench challenge, credited in the header of this file. -/
structure GraphDrawing (G : SimpleGraph V) where
  /-- An injective numbering of the vertices, used to orient edges and pairs of edges. -/
  ind : V → ℕ
  ind_injective : Injective ind
  /-- The position of each vertex. -/
  vertexMap : V → ℝ × ℝ
  vertexMap_injective : Injective vertexMap
  /-- The arc drawn for each (oriented) edge. -/
  edgeArc : ∀ ⦃u v : V⦄, G.Adj u v → Path (vertexMap u) (vertexMap v)
  /-- An arc has no self-intersections. -/
  no_self_cross : ∀ u v : V, ∀ h : G.Adj u v, Injective (edgeArc h).toFun
  /-- An arc avoids every vertex other than its endpoints. -/
  no_vertex_on_edge : ∀ u v w : V, ∀ h : G.Adj u v,
    w ≠ u → w ≠ v → vertexMap w ∉ range (edgeArc h).toFun
  /-- The two orientations of an edge are drawn on the same set. -/
  no_double_edge : ∀ u v : V, ∀ h : G.Adj u v,
    range (edgeArc h).toFun = range (edgeArc (G.adj_symm h)).toFun
  /-- Arcs of distinct edges meet in finitely many points. -/
  finite_crossings : ∀ u₁ v₁ u₂ v₂ : V, ∀ h₁ : G.Adj u₁ v₁, ∀ h₂ : G.Adj u₂ v₂,
    ({u₁, v₁} : Set V) ≠ {u₂, v₂} →
    (range (edgeArc h₁).toFun ∩ range (edgeArc h₂).toFun).Finite
  /-- The recorded crossings: a point and two edges, each with its smaller endpoint first. -/
  crossings : Finset ((ℝ × ℝ) × V × V × V × V)
    /-- A record is a crossing exactly when its point lies on both arcs and on no vertex, the edges
  are distinct and the records are in the normal order described above. Each unordered pair
  of distinct edges whose arcs share a non-vertex point has exactly one record at that point. -/
  crossings_spec : ∀ (p : ℝ × ℝ) (u₁ v₁ u₂ v₂ : V),
    (p, u₁, v₁, u₂, v₂) ∈ crossings ↔
      ∃ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
        ind u₁ < ind v₁ ∧
        ind u₂ < ind v₂ ∧
        (ind u₁ < ind u₂ ∨ (ind u₁ = ind u₂ ∧ ind v₁ < ind v₂)) ∧
        ({u₁, v₁} : Set V) ≠ {u₂, v₂} ∧
        p ∈ range (edgeArc h₁).toFun ∧
        p ∈ range (edgeArc h₂).toFun ∧
        p ∉ range vertexMap

namespace GraphDrawing

variable {G : SimpleGraph V} (D : GraphDrawing G)

/-- The number of crossings of a drawing. -/
def numCrossings : ℕ := D.crossings.card

end GraphDrawing

/-- The crossing number of `G`: the least number of crossings of a drawing of `G` in the plane. -/
def CrossingNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (D : GraphDrawing G), (D.numCrossings : ℕ∞)

end

end MathlibExt.Geometry.SzemerediTrotter
