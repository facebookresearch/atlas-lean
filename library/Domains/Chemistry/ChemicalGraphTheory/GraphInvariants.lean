/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Powerset
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Topological indices of molecular graphs

Distance-based, degree-based, matching-based and spectral invariants of finite simple graphs
used in chemical graph theory: the Szeged, Randić, Zagreb, Hosoya and Estrada indices, the
orders of the two sides of an edge of a tree, the Djoković–Winkler relation and its classes,
and a combinatorial model of benzenoid graphs.

The hexagonal tiling of the plane is modelled combinatorially. Hexagons are indexed by their
centres, the points of the triangular lattice in axial coordinates $\mathbb{Z} \times \mathbb{Z}$.
A vertex of the tiling is recorded by the three hexagons around it, a triangle of three pairwise
adjacent centres, and the edge of the tiling shared by two adjacent hexagons joins the two
triangles that contain both of their centres.
-/

@[expose] public section

namespace Domains.Chemistry.ChemicalGraphTheory

/-- **Vertices strictly closer to one end of an edge.** For a simple graph $G$ and vertices
$u$ and $v$, the number $n_u(uv)$ of vertices $w$ of $G$ with $d(w, u) < d(w, v)$, where $d$ is
the path distance of $G$. Vertices at equal distance from $u$ and $v$ are counted in neither
$n_u(uv)$ nor $n_v(uv)$. The distance between two vertices in different connected components
is taken to be $0$.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 1, p. 328). -/
noncomputable def szegedCloserVertexCount {V : Type*} (G : SimpleGraph V) (u v : V) : ℕ :=
  Nat.card {w : V // G.dist w u < G.dist w v}

/-- **Szeged index.** For a simple graph $G$ on the vertex set $\{0, \dots, n - 1\}$, the
Szeged index

$$\operatorname{Sz}(G) = \sum_{uv \in E(G)} n_u(uv)\, n_v(uv),$$

where $n_u(uv)$ is the number of vertices strictly closer to $u$ than to $v$ (with the
convention above for vertices in different components). Each edge is counted once.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 1, p. 328). -/
noncomputable def szegedIndexOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ :=
  ∑ u : Fin n, ∑ v : Fin n,
    if u < v ∧ G.Adj u v then
      szegedCloserVertexCount G u v * szegedCloserVertexCount G v u
    else 0

/-- **Randić connectivity index.** For a finite simple graph $G$ on the vertex set
$\{0, \dots, n - 1\}$ with vertex degrees $d_v$, the Randić (connectivity, or branching) index

$$R(G) = \sum_{uv \in E(G)} \frac{1}{\sqrt{d_u d_v}},$$

each edge being counted once.

Source: X. Li and Y. Shi, *A survey on the Randić index*, MATCH Communications in Mathematical
and in Computer Chemistry 59 (2008) 127–156 (Section 1, p. 128, the case $\alpha = -1/2$). -/
noncomputable def randicConnectivityIndex {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n,
    if u < v ∧ G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0

/-- **First Zagreb index.** For a finite simple graph $G$ on the vertex set
$\{0, \dots, n - 1\}$ with vertex degrees $d_v$, the first Zagreb index
$M_1(G) = \sum_{v} d_v^2$.

Source: S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1)
(2011) 17–19, https://doi.org/10.5562/cca1579 (p. 17). -/
def zagrebFirstIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ∑ v : Fin n, G.degree v ^ 2

/-- **Second Zagreb index.** For a finite simple graph $G$ on the vertex set
$\{0, \dots, n - 1\}$ with vertex degrees $d_v$, the second Zagreb index
$M_2(G) = \sum_{uv \in E(G)} d_u d_v$, each edge being counted once.

Source: S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1)
(2011) 17–19, https://doi.org/10.5562/cca1579 (p. 17). -/
def zagrebSecondIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj u v then G.degree u * G.degree v else 0

/-- **The disjoint union of the star $K_{1,5}$ and the triangle $K_3$.** The graph on the nine
vertices $0, \dots, 8$ in which vertex $0$ is adjacent to each of $1, \dots, 5$, the vertices
$6$, $7$ and $8$ are pairwise adjacent, and there are no other edges.

Source: S. Stevanović, *On a relation between the Zagreb indices*, Croatica Chemica Acta 84(1)
(2011) 17–19, https://doi.org/10.5562/cca1579 (p. 18, which attributes this graph to P. Hansen
and D. Vukičević). -/
def starK15UnionTriangleGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun u v : Fin 9 ↦
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 5) ∨ (6 ≤ u.val ∧ 6 ≤ v.val)

/-- Adjacency in the disjoint union of $K_{1,5}$ and $K_3$ is decidable. -/
instance : DecidableRel starK15UnionTriangleGraph.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun u v : Fin 9 ↦
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 5) ∨ (6 ≤ u.val ∧ 6 ≤ v.val)).Adj

/-- **Hosoya index.** For a finite simple graph $G$ on the vertex set $\{0, \dots, n - 1\}$,
the Hosoya index $Z(G)$ is the number of matchings of $G$: sets of pairwise disjoint edges of
$G$, the empty set included.

Source: S. Wagner and I. Gutman, *Maxima and minima of the Hosoya index and the
Merrifield-Simmons index: a survey of results and techniques*, Acta Applicandae Mathematicae
112(3) (2010) 323–346, https://doi.org/10.1007/s10440-010-9575-5; read in the authors'
preprint (Section 1), which defines $Z(G)$ as the sum over $k \ge 0$ of the
number of ways to choose $k$ pairwise disjoint edges of $G$, this number being $1$ for $k = 0$,
crediting H. Hosoya (1971). -/
def hosoyaMatchingIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (G.edgeFinset.powerset.filter fun M ↦
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : Fin n, v ∈ e → v ∉ f).card

/-- **Estrada index.** For a finite simple graph $G$ on the vertex set $\{0, \dots, n - 1\}$
with adjacency eigenvalues $\lambda_1, \dots, \lambda_n$, listed with multiplicity, the Estrada
index $EE(G) = \sum_{i=1}^{n} e^{\lambda_i}$.

Source: H. Deng, *A proof of a conjecture on the Estrada index*, MATCH Communications in
Mathematical and in Computer Chemistry 62 (2009) 599–606 (p. 599). -/
noncomputable def estradaSpectralIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℝ :=
  ∑ i : Fin n, Real.exp ((G.isHermitian_adjMatrix ℝ).eigenvalues i)

/-- **Order of the side of an edge end.** For a simple graph $T$ on the vertex set
$\{0, \dots, n - 1\}$ and vertices $u$ and $v$, the number of vertices in the connected
component containing $u$ of the graph $T - uv$ obtained from $T$ by deleting the edge $uv$ and
keeping every vertex.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 2, p. 329). -/
noncomputable def treeEdgeComponentOrder {n : ℕ} (T : SimpleGraph (Fin n)) (u v : Fin n) :
    ℕ :=
  Nat.card ((T.deleteEdges {s(u, v)}).connectedComponentMk u).supp

/-- **Djoković–Winkler relation.** Two pairs $e = xy$ and $f = uv$ of vertices of a simple
graph $G$ are related, written $e \mathbin{\Theta} f$, if

$$d(x, u) + d(y, v) \ne d(x, v) + d(y, u),$$

where $d$ is the path distance of $G$, for some labelling of the ends of $e$ and of $f$. The
distance between two vertices in different connected components is taken to be $0$.

Source: S. Klavžar, *A bird's eye view of the cut method and a survey of its applications in
chemical graph theory*, MATCH Communications in Mathematical and in Computer Chemistry 60 (2008)
255–274 (Section 3, p. 258). -/
def djokovicWinklerRelated {V : Type*} (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ x y u v : V, e = s(x, y) ∧ f = s(u, v) ∧
    G.dist x u + G.dist y v ≠ G.dist x v + G.dist y u

open Classical in
/-- **Djoković–Winkler classes.** For a finite simple graph $G$ with edge set $E$, the set of
the sets $\{f \in E : e \mathbin{\Theta} f\}$ for $e \in E$, each listed once, where $\Theta$ is
the Djoković–Winkler relation.

Source: S. Klavžar, *A bird's eye view of the cut method and a survey of its applications in
chemical graph theory*, MATCH Communications in Mathematical and in Computer Chemistry 60 (2008)
255–274 (Section 3, p. 258). -/
noncomputable def djokovicWinklerClasses {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.image fun e ↦ G.edgeFinset.filter (djokovicWinklerRelated G e)

/-- **Adjacency of hexagon centres.** The centres of the regular hexagonal tiling form the
triangular lattice, written in axial coordinates as the points of $\mathbb{Z} \times \mathbb{Z}$.
Two centres $a$ and $b$ are adjacent, meaning that their hexagons share an edge, when $b - a$ is
one of the six unit steps $\pm(1, 0)$, $\pm(0, 1)$ and $\pm(-1, 1)$.

Source: derived here. -/
def hexagonCenterGraph : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun a b : ℤ × ℤ ↦ b - a = (1, 0) ∨ b - a = (0, 1) ∨ b - a = (-1, 1)

/-- Adjacency of hexagon centres is decidable. -/
instance : DecidableRel hexagonCenterGraph.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun a b : ℤ × ℤ ↦
    b - a = (1, 0) ∨ b - a = (0, 1) ∨ b - a = (-1, 1)).Adj

/-- **Vertices of the hexagonal tiling.** A vertex of the regular hexagonal tiling is recorded
by the set of the three hexagons around it: a set of three pairwise adjacent hexagon centres.
The six vertices of the hexagon with centre $h$ are the six such sets that contain $h$.

Source: derived here. -/
abbrev HoneycombVertex : Type :=
  {T : Finset (ℤ × ℤ) // T.card = 3 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → hexagonCenterGraph.Adj a b}

/-- **Vertices of a benzenoid graph.** For a finite set $H$ of hexagon centres, the vertices of
the hexagonal tiling that lie on at least one hexagon with centre in $H$.

Source: derived here. -/
abbrev BenzenoidVertex (H : Finset (ℤ × ℤ)) : Type :=
  {t : HoneycombVertex // ∃ h ∈ t.1, h ∈ H}

/-- **Benzenoid graph.** For a finite set $H$ of hexagon centres, the graph whose vertices are
the vertices of the tiling on the hexagons with centres in $H$, two of them being adjacent when
they are the two ends of an edge of the tiling that lies on a hexagon with centre in $H$. In the
encoding by triangles of centres, the two ends of an edge of the tiling are two triangles with
exactly two common centres, those of the two hexagons on either side of the edge, and the edge
lies on a hexagon with centre in $H$ when one of these two centres is in $H$.

Source: N. Tratnik, *The Wiener polarity index of benzenoid systems and nanotubes*, Croatica Chemica
Acta 91(3) (2018) 309–315, https://doi.org/10.5562/cca3291 (p. 310), which defines a benzenoid
system as the part of the hexagonal lattice, vertices and edges, on and inside a cycle $Z$ of the
lattice, with the hexagons inside $Z$ as its hexagons. The encoding by triangles of hexagon centres
is derived here. -/
def benzenoidGraph (H : Finset (ℤ × ℤ)) : SimpleGraph (BenzenoidVertex H) :=
  SimpleGraph.fromRel fun t t' : BenzenoidVertex H ↦
    (t.1.1 ∩ t'.1.1).card = 2 ∧ ∃ h ∈ t.1.1 ∩ t'.1.1, h ∈ H

/-- **Elementary cut.** Let $e$ be an edge of the benzenoid graph of $H$, separating the
adjacent hexagons with centres $h_0$ and $h_1$. The elementary cut of $e$ is the set of edges
of the benzenoid graph crossed by the straight segment through the midpoint of $e$ orthogonal
to $e$, extended in both directions until it first meets the boundary. That segment runs along
the line of centres $h_0 + j (h_1 - h_0)$, $j \in \mathbb{Z}$, and an edge $f$ of the benzenoid
graph lies in the cut exactly when, for some integer $k$, $f$ separates the hexagons with
centres $h_0 + k (h_1 - h_0)$ and $h_0 + (k + 1)(h_1 - h_0)$ and every centre
$h_0 + j (h_1 - h_0)$ with $0 < j \le k$ or with $k < j \le 0$ lies in $H$. The cut of $e$
contains $e$, the case $k = 0$.

Source: N. Tratnik, *The Wiener polarity index of benzenoid systems and nanotubes*, Croatica Chemica
Acta 91(3) (2018) 309–315, https://doi.org/10.5562/cca3291 (p. 310), which defines an elementary cut
of a benzenoid system as the straight segment through the midpoint of a boundary edge, orthogonal to
it, up to the next boundary edge it meets, and also as the set of edges this segment crosses. The
description by lines of hexagon centres is derived here. -/
def benzenoidElementaryCut (H : Finset (ℤ × ℤ)) (e : Sym2 (BenzenoidVertex H)) :
    Set (Sym2 (BenzenoidVertex H)) :=
  {f | f ∈ (benzenoidGraph H).edgeSet ∧
    ∃ (t₁ t₂ u₁ u₂ : BenzenoidVertex H) (h₀ h₁ : ℤ × ℤ) (k : ℤ),
      e = s(t₁, t₂) ∧ f = s(u₁, u₂) ∧ t₁.1.1 ∩ t₂.1.1 = {h₀, h₁} ∧
        u₁.1.1 ∩ u₂.1.1 = {h₀ + k • (h₁ - h₀), h₀ + (k + 1) • (h₁ - h₀)} ∧
        ∀ j : ℤ, (0 < j ∧ j ≤ k ∨ k < j ∧ j ≤ 0) → h₀ + j • (h₁ - h₀) ∈ H}

end Domains.Chemistry.ChemicalGraphTheory
