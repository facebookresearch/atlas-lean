/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card

/-!
# Cubic polyhedra and fullerene graphs

A cubic polyhedron on a finite vertex set $V$ is recorded by its graph and by its faces, given as
vertex sets: the graph is $3$-regular and $3$-connected, each face induces a cycle, the two ends
of every edge lie together in exactly two faces, and Euler's relation
$\lvert V\rvert - \lvert E\rvert + \lvert F\rvert = 2$ holds for the numbers of vertices, edges
and faces. A fullerene graph is a cubic polyhedron all of whose faces are pentagons or hexagons.

## References

B. Grünbaum and T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics on Certain
Polyhedra*, Canadian Journal of Mathematics 15 (1963), 744–751,
https://doi.org/10.4153/cjm-1963-071-3; F. Kardoš, D. Král', J. Miškuf and J.-S. Sereni,
*Fullerene graphs have exponentially many perfect matchings*, Journal of Mathematical Chemistry 46
(2009), 443–447, https://doi.org/10.1007/s10910-008-9471-7, read as arXiv:0801.1438v2;
W. P. Thurston, *Shapes of polyhedra and triangulations of the sphere*, Geometry & Topology
Monographs 1 (1998), 511–549, https://doi.org/10.2140/gtm.1998.1.511, read as
arXiv:math/9801088v2.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Domains.Chemistry.BenzenoidsFullerenes

/-- A cubic polyhedron on a vertex type $V$: a graph on the finite set $V$ with at least four
vertices, in which every vertex has exactly three neighbours and deleting any set of at most two
vertices leaves a connected graph, together with a finite family of faces, given as vertex sets,
such that every face has at least three vertices and induces a connected graph in which every
vertex has exactly two neighbours, the two ends of every edge lie together in exactly two faces,
and $\lvert V\rvert - \lvert E\rvert + \lvert F\rvert = 2$ for the numbers of vertices, edges
and faces.

Source: B. Grünbaum and T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics on
Certain Polyhedra*, Canadian Journal of Mathematics 15 (1963), 744–751 (§1, p. 744, footnote 1,
and p. 745), https://doi.org/10.4153/cjm-1963-071-3, for convex trivalent polyhedra, whose graphs
are the cubic $3$-connected planar graphs, with the faces determined by the graph; the encoding by
faces and Euler's relation is derived here. -/
structure CubicPolyhedron (V : Type*) where
  /-- The graph of the polyhedron. -/
  graph : SimpleGraph V
  /-- The faces, as vertex sets. -/
  faces : Finset (Finset V)
  /-- The vertex type is finite. -/
  finite : Finite V
  /-- There are at least four vertices. -/
  four_le_card : 4 ≤ Nat.card V
  /-- Every vertex has exactly three neighbours. -/
  cubic : ∀ v : V, Nat.card (graph.neighborSet v) = 3
  /-- Deleting any set of at most two vertices leaves a connected graph. -/
  threeConnected : ∀ s : Finset V, s.card ≤ 2 → (graph.induce (s : Set V)ᶜ).Connected
  /-- Every face has at least three vertices. -/
  three_le_card_face : ∀ f ∈ faces, 3 ≤ f.card
  /-- Every face induces a connected graph in which every vertex has exactly two neighbours. -/
  face_isCycle : ∀ f ∈ faces, (graph.induce (f : Set V)).Connected ∧
    ∀ v : ↥(f : Set V), Nat.card ((graph.induce (f : Set V)).neighborSet v) = 2
  /-- The two ends of every edge lie together in exactly two faces. -/
  edge_two_faces : ∀ u v : V, graph.Adj u v →
    Set.ncard {f : Finset V | f ∈ faces ∧ u ∈ f ∧ v ∈ f} = 2
  /-- Euler's relation for the sphere. -/
  euler : (Nat.card V : ℤ) - Nat.card graph.edgeSet + faces.card = 2

/-- A fullerene graph: a cubic polyhedron all of whose faces have five or six vertices, that is,
are pentagons or hexagons.

Source: F. Kardoš, D. Král', J. Miškuf and J.-S. Sereni, *Fullerene graphs have exponentially
many perfect matchings*, Journal of Mathematical Chemistry 46 (2009), 443–447,
https://doi.org/10.1007/s10910-008-9471-7, read as arXiv:0801.1438v2 (Abstract, p. 1, and §1,
p. 2), where a fullerene graph is a planar cubic $3$-connected graph with only pentagonal and
hexagonal faces; its encoding as a cubic polyhedron is derived here. -/
structure FullereneGraph (V : Type*) extends CubicPolyhedron V where
  /-- Every face is a pentagon or a hexagon. -/
  face_card : ∀ f ∈ faces, f.card = 5 ∨ f.card = 6

/-- The number $f_5$ of faces with exactly five vertices of a cubic polyhedron.

Source: derived here. -/
def CubicPolyhedron.pentagonCount {V : Type*} (P : CubicPolyhedron V) : ℕ :=
  (P.faces.filter fun f => f.card = 5).card

/-- The number $f_6$ of faces with exactly six vertices of a cubic polyhedron.

Source: derived here. -/
def CubicPolyhedron.hexagonCount {V : Type*} (P : CubicPolyhedron V) : ℕ :=
  (P.faces.filter fun f => f.card = 6).card

/-- A graph on the vertex set $\{0, 1, \dots, n - 1\}$ is a fullerene graph when it is the graph
of some fullerene structure on that vertex set.

Source: derived here. -/
def IsFullereneGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ F : FullereneGraph (Fin n), F.graph = G

/-- The isomorphism classes of fullerene graphs on the vertex set $\{0, 1, \dots, n - 1\}$: two
such graphs are identified when they are isomorphic as graphs.

Source: derived here. -/
def FullereneIsoClass (n : ℕ) : Type :=
  Quot fun G H : {G : SimpleGraph (Fin n) // IsFullereneGraph G} => Nonempty (G.1 ≃g H.1)

/-- The number $N(n)$ of isomorphism classes of fullerene graphs with at most $n$ vertices: the
sum over $m \le n$ of the number of isomorphism classes of fullerene graphs with $m$ vertices,
where the number of elements of an infinite set is taken to be $0$.

Source: W. P. Thurston, *Shapes of polyhedra and triangulations of the sphere*, Geometry &
Topology Monographs 1 (1998), 511–549 (§6, p. 538), https://doi.org/10.2140/gtm.1998.1.511, read
as arXiv:math/9801088v2, which counts triangulations of the sphere up to isomorphism by their
number of triangles; the count of fullerene graphs by vertices is derived here. -/
noncomputable def fullereneCountUpTo (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), Nat.card (FullereneIsoClass m)

end Domains.Chemistry.BenzenoidsFullerenes
