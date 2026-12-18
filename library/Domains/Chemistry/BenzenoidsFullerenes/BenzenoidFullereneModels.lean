/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Lattice.Nat
public import Domains.Chemistry.BenzenoidsFullerenes.FullereneModels

/-!
# Benzenoid systems, Kekulé structures and leapfrogs

Shared combinatorial definitions for the statements on benzenoids, fullerenes and aromatic
sextets.

## i. The hexagonal lattice

The regular hexagonal lattice, drawn so that one third of its edges are vertical, is encoded on
$\mathbb Z^2$ in brick-wall coordinates. The point $(i, j)$ is joined to $(i + 1, j)$, a slanted
edge of the drawing, and, when $i + j$ is even, to $(i, j + 1)$, a vertical edge. With vertical
edges of length $2$ and slanted edges of vertical rise $1$, the height of $(i, j)$ in the drawing
is $3j + 1$ when $i + j$ is even and $3j$ otherwise, and its abscissa is a positive multiple of
$i$. The two colour classes are the points with $i + j$ even (black) and odd (white).

## ii. Hexagons and benzenoid systems

The hexagon with label $s = (a, b)$ has the six vertices $(2a - b + x, b + y)$ with
$x \in \{0, 1, 2\}$ and $y \in \{0, 1\}$, and labels are adjacent in the dual triangular lattice
when they differ by $\pm(1, 0)$, $\pm(0, 1)$ or $\pm(1, 1)$. A benzenoid system is encoded by its
finite set of hexagons, connected in the dual lattice and with connected complement; its graph
joins two of its vertices when a lattice edge joins them inside one of its hexagons.

## References

S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8 (not read; unverified);
P. John and H. Sachs, *Calculating the numbers of perfect matchings and of spanning trees,
Pauling's orders, the characteristic polynomial, and the eigenvectors of a benzenoid system*,
Topics in Current Chemistry 153 (1990), 145–179, https://doi.org/10.1007/3-540-51505-4_22
(not read; unverified).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Domains.Chemistry.BenzenoidsFullerenes

open Polynomial

/-! ## A. Kekulé structures of a graph -/

/-- The number $K(G)$ of Kekulé structures (perfect matchings) of a graph $G$, counted as
subgraphs of $G$ that are perfect matchings, with $K(G) = 0$ when $G$ has infinitely many perfect
matchings.

Source: F. Kardoš, D. Král', J. Miškuf and J.-S. Sereni, *Fullerene graphs have exponentially
many perfect matchings*, Journal of Mathematical Chemistry 46 (2009), 443–447,
https://doi.org/10.1007/s10910-008-9471-7, read as arXiv:0801.1438v2 (§1, p. 2), which
identifies Kekulé structures with perfect matchings; S. J. Cyvin and I. Gutman, *Kekulé
Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry 46, Springer, 1988, Ch. 3,
pp. 24–32 (not read; unverified), https://doi.org/10.1007/978-3-662-00892-8. -/
noncomputable def kekuleCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {M : G.Subgraph // M.IsPerfectMatching}

/-! ## B. The hexagonal lattice -/

/-- The generating relation of the hexagonal lattice in brick-wall coordinates on $\mathbb Z^2$:
$(i, j)$ is related to $(i + 1, j)$, a slanted edge, and, when $i + j$ is even, to $(i, j + 1)$,
a vertical edge.

Source: derived here. -/
def hexLatticeRel (p q : ℤ × ℤ) : Prop :=
  (q.2 = p.2 ∧ q.1 = p.1 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1 ∧ (p.1 + p.2) % 2 = 0)

/-- The regular hexagonal (honeycomb) lattice, drawn with one third of its edges vertical, as the
graph on $\mathbb Z^2$ in which $(i, j)$ is adjacent to $(i + 1, j)$ and $(i - 1, j)$, to
$(i, j + 1)$ when $i + j$ is even, and to $(i, j - 1)$ when $i + j$ is odd.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 2, pp. 8–23 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8; the brick-wall coordinates are derived here. -/
def hexLattice : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel hexLatticeRel

/-- The black colour class of the hexagonal lattice: the points $(i, j)$ with $i + j$ even.

Source: derived here. -/
def IsBlack (p : ℤ × ℤ) : Prop :=
  (p.1 + p.2) % 2 = 0

/-- The height of the lattice point $(i, j)$ in the drawing with vertical edges of length $2$ and
slanted edges of vertical rise $1$: $3j + 1$ when $i + j$ is even and $3j$ otherwise.

Source: derived here. -/
def hexHeight (p : ℤ × ℤ) : ℤ :=
  3 * p.2 + if (p.1 + p.2) % 2 = 0 then 1 else 0

/-- The six vertices of the lattice hexagon with label $s = (a, b)$: the points
$(2a - b + x, b + y)$ with $x \in \{0, 1, 2\}$ and $y \in \{0, 1\}$.

Source: derived here. -/
def hexagonVertices (s : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(2 * s.1 - s.2, s.2), (2 * s.1 - s.2 + 1, s.2), (2 * s.1 - s.2 + 2, s.2),
    (2 * s.1 - s.2, s.2 + 1), (2 * s.1 - s.2 + 1, s.2 + 1), (2 * s.1 - s.2 + 2, s.2 + 1)}

/-- The dual triangular lattice of hexagon labels: the labels $s$ and $t$ are adjacent when
$t - s$ is one of $\pm(1, 0)$, $\pm(0, 1)$ and $\pm(1, 1)$.

Source: derived here. -/
def hexagonGraph : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun s t =>
    t = (s.1 + 1, s.2) ∨ t = (s.1, s.2 + 1) ∨ t = (s.1 + 1, s.2 + 1)

/-! ## C. Benzenoid systems -/

/-- A benzenoid system, recorded by its finite set of hexagon labels: the set is connected in the
dual triangular lattice, so in particular it is nonempty, and its complement in the set of all
labels is connected in the dual triangular lattice, so that the system has no holes.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 2, pp. 8–23 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8, where a benzenoid system is the part of the hexagonal
lattice on and inside one of its cycles; the encoding by sets of hexagons is derived here. -/
structure BenzenoidSystem where
  /-- The hexagons of the system, by label. -/
  hexagons : Finset (ℤ × ℤ)
  /-- The hexagons form a nonempty set that is connected in the dual triangular lattice. -/
  connected : (hexagonGraph.induce (hexagons : Set (ℤ × ℤ))).Connected
  /-- The complement of the set of hexagons is connected in the dual triangular lattice. -/
  noHoles : (hexagonGraph.induce (hexagons : Set (ℤ × ℤ))ᶜ).Connected

namespace BenzenoidSystem

/-- The vertex set of a benzenoid system: the union of the vertex sets of its hexagons.

Source: derived here. -/
def vertices (B : BenzenoidSystem) : Finset (ℤ × ℤ) :=
  B.hexagons.biUnion hexagonVertices

/-- The vertices of a benzenoid system, as a type.

Source: derived here. -/
abbrev Vertex (B : BenzenoidSystem) : Type :=
  {p : ℤ × ℤ // p ∈ B.vertices}

/-- The hexagons of a benzenoid system, as a type.

Source: derived here. -/
abbrev Hexagon (B : BenzenoidSystem) : Type :=
  {s : ℤ × ℤ // s ∈ B.hexagons}

/-- The graph of a benzenoid system: two of its vertices are adjacent when an edge of the
hexagonal lattice joins them and both lie on one hexagon of the system.

Source: derived here. -/
def graph (B : BenzenoidSystem) : SimpleGraph B.Vertex :=
  SimpleGraph.fromRel fun u v =>
    hexLattice.Adj u.1 v.1 ∧ ∃ s ∈ B.hexagons, u.1 ∈ hexagonVertices s ∧ v.1 ∈ hexagonVertices s

/-- A peak of a benzenoid system: a vertex whose height in the drawing with vertical edges is
greater than the height of each of its neighbours in the system.

Source: B.-H. He, J. Langner, R. Podeszwa and H. A. Witek, *Can the John–Sachs Theorem Be Extended
to Clar Covers?*, MATCH Communications in Mathematical and in Computer Chemistry 86 (2021), 141–163,
https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_141-163.pdf, §2, p. 143, where a
peak is a vertex all of whose neighbours lie below it; S. J. Cyvin and I. Gutman, *Kekulé Structures
in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry 46, Springer, 1988, Ch. 2, p. 10 (not read; unverified), page from the book's subject index, https://doi.org/10.1007/978-3-662-00892-8. -/
def IsPeak (B : BenzenoidSystem) (v : B.Vertex) : Prop :=
  ∀ w : B.Vertex, B.graph.Adj v w → hexHeight w.1 < hexHeight v.1

/-- A valley of a benzenoid system: a vertex whose height in the drawing with vertical edges is
less than the height of each of its neighbours in the system.

Source: B.-H. He, J. Langner, R. Podeszwa and H. A. Witek, *Can the John–Sachs Theorem Be Extended
to Clar Covers?*, MATCH Communications in Mathematical and in Computer Chemistry 86 (2021), 141–163,
https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_141-163.pdf, §2, p. 143, where a
valley is a vertex all of whose neighbours lie above it; S. J. Cyvin and I. Gutman, *Kekulé
Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry 46, Springer, 1988, Ch. 2, p. 10
(not read; unverified), page from the book's subject index,
https://doi.org/10.1007/978-3-662-00892-8. -/
def IsValley (B : BenzenoidSystem) (v : B.Vertex) : Prop :=
  ∀ w : B.Vertex, B.graph.Adj v w → hexHeight v.1 < hexHeight w.1

/-- The peaks of a benzenoid system, as a type.

Source: derived here. -/
abbrev Peak (B : BenzenoidSystem) : Type :=
  {v : B.Vertex // B.IsPeak v}

/-- The valleys of a benzenoid system, as a type.

Source: derived here. -/
abbrev Valley (B : BenzenoidSystem) : Type :=
  {v : B.Vertex // B.IsValley v}

/-- A monotone walk in a benzenoid system: a walk along which the height in the drawing with
vertical edges strictly decreases at every step.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, p. 26 (not read; unverified), page from the book's subject index, entry for monotonic paths, https://doi.org/10.1007/978-3-662-00892-8; B.-H. He, J. Langner,
R. Podeszwa and H. A. Witek, *Can the John–Sachs Theorem Be Extended to Clar Covers?*, MATCH
Communications in Mathematical and in Computer Chemistry 86 (2021), 141–163,
https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_141-163.pdf, §2, p. 143, for the
vertices reached from a peak by going only downward. -/
def IsMonotoneWalk (B : BenzenoidSystem) {u v : B.Vertex} (w : B.graph.Walk u v) : Prop :=
  ∀ d ∈ w.darts, hexHeight d.snd.1 < hexHeight d.fst.1

/-- The number of monotone walks from $u$ to $v$ in a benzenoid system, taken to be $0$ if there
were infinitely many.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, p. 26 (not read; unverified), page from the book's subject index, entry for monotonic paths, https://doi.org/10.1007/978-3-662-00892-8. -/
noncomputable def monotonePathCount (B : BenzenoidSystem) (u v : B.Vertex) : ℕ :=
  Nat.card {w : B.graph.Walk u v // B.IsMonotoneWalk w}

/-- For vertices $P_0, \dots, P_{k-1}$ and $Q_0, \dots, Q_{k-1}$ of a benzenoid system, the
families of $k$ pairwise vertex-disjoint monotone walks joining $P_i$ to $Q_{\sigma(i)}$ for each
$i$, for a permutation $\sigma$ of $\{0, \dots, k - 1\}$, each family recorded together with
$\sigma$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, p. 26 (not read; unverified), page from the book's subject index, entry for independent monotonic paths, https://doi.org/10.1007/978-3-662-00892-8. -/
def MonotonePathSystem (B : BenzenoidSystem) {k : ℕ} (P Q : Fin k → B.Vertex) : Type :=
  {F : (σ : Equiv.Perm (Fin k)) ×
      ((i : Fin k) → {w : B.graph.Walk (P i) (Q (σ i)) // B.IsMonotoneWalk w}) //
    ∀ i j : Fin k, i ≠ j → ∀ v : B.Vertex, v ∈ (F.2 i).1.support → v ∉ (F.2 j).1.support}

/-- An internal vertex of a benzenoid system: a vertex $v$ such that every lattice hexagon having
$v$ among its six vertices is a hexagon of the system.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 2, pp. 8–23 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8, for internal vertices; their description by lattice
hexagons is derived here. -/
def IsInternal (B : BenzenoidSystem) (v : B.Vertex) : Prop :=
  ∀ s : ℤ × ℤ, v.1 ∈ hexagonVertices s → s ∈ B.hexagons

/-- The hexagon with label $s$ is alternating for a subgraph $M$ of the graph of a benzenoid
system when $s$ is a hexagon of the system and every vertex of $s$ is adjacent in $M$ to some
vertex of $s$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, pp. 24–32 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
def IsAlternatingHexagon (B : BenzenoidSystem) (M : B.graph.Subgraph) (s : ℤ × ℤ) : Prop :=
  s ∈ B.hexagons ∧ ∀ v : B.Vertex, v.1 ∈ hexagonVertices s →
    ∃ w : B.Vertex, w.1 ∈ hexagonVertices s ∧ M.Adj v w

/-- The edges of the graph of a benzenoid system both of whose ends are vertices of the hexagon
with label $s$.

Source: derived here. -/
def hexagonEdgeSet (B : BenzenoidSystem) (s : ℤ × ℤ) : Set (Sym2 B.Vertex) :=
  {e | e ∈ B.graph.edgeSet ∧ ∀ v ∈ e, v.1 ∈ hexagonVertices s}

/-- The vertices of a benzenoid system that lie on none of the hexagons with labels in a set
$S$.

Source: derived here. -/
def remainingVertices (B : BenzenoidSystem) (S : Finset (ℤ × ℤ)) : Set B.Vertex :=
  {v | ∀ s ∈ S, v.1 ∉ hexagonVertices s}

/-- A Clar set of a benzenoid system $B$: a set $S$ of pairwise vertex-disjoint hexagons of $B$
such that the graph $B - V(S)$ induced on the vertices lying on no hexagon of $S$ has
$K(B - V(S)) > 0$; when no vertex remains, that graph has exactly one perfect matching.

Source: E. R. Bérczi-Kovács and A. Bernáth, *The complexity of the Clar number problem and an FPT
algorithm*, arXiv:1508.06889v1 (2015), §1, p. 2, which defines Clar sets of $2$-connected plane
graphs with a perfect matching and notes that a set of pairwise vertex-disjoint even faces is a Clar
set exactly when deleting their vertices leaves a graph with a perfect matching; E. Bérczi-Kovács
and A. Frank, *A network flow approach to a common generalization of Clar and Fries numbers*,
Discrete Mathematics 347 (2024), 114145, https://doi.org/10.1016/j.disc.2024.114145, read as
arXiv:2307.03285v2, §1, p. 2. -/
def IsClarSet (B : BenzenoidSystem) (S : Finset (ℤ × ℤ)) : Prop :=
  S ⊆ B.hexagons ∧
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (hexagonVertices s) (hexagonVertices t)) ∧
    0 < kekuleCount (B.graph.induce (B.remainingVertices S))

/-- The Clar number $\mathrm{Cl}(B)$ of a benzenoid system $B$: the largest size of a Clar set of
$B$, and $0$ when $B$ has no Clar set.

Source: E. R. Bérczi-Kovács and A. Bernáth, *The complexity of the Clar number problem and an FPT
algorithm*, arXiv:1508.06889v1 (2015), §1, p. 2; E. Bérczi-Kovács and A. Frank, *A network flow
approach to a common generalization of Clar and Fries numbers*, Discrete Mathematics 347 (2024),
114145, https://doi.org/10.1016/j.disc.2024.114145, read as arXiv:2307.03285v2, §1, p. 2; the value
$0$ without a Clar set is a convention here. -/
noncomputable def clarNumber (B : BenzenoidSystem) : ℕ :=
  sSup {n | ∃ S : Finset (ℤ × ℤ), B.IsClarSet S ∧ S.card = n}

/-- The Fries number $\mathrm{Fr}(B)$ of a benzenoid system $B$: the largest number of hexagons of
$B$ that are alternating for a single perfect matching of the graph of $B$, and $0$ when that
graph has no perfect matching.

Source: E. Bérczi-Kovács and A. Frank, *A network flow approach to a common generalization of Clar
and Fries numbers*, Discrete Mathematics 347 (2024), 114145,
https://doi.org/10.1016/j.disc.2024.114145, read as arXiv:2307.03285v2, §1, p. 2, where the Fries
number of a plane graph with a perfect matching is the largest number of its inner faces that
alternate for a single perfect matching; the value $0$ without a perfect matching is a convention
here. -/
noncomputable def friesNumber (B : BenzenoidSystem) : ℕ :=
  sSup {n | ∃ M : B.graph.Subgraph, M.IsPerfectMatching ∧
    Set.ncard {s : ℤ × ℤ | B.IsAlternatingHexagon M s} = n}

end BenzenoidSystem

open BenzenoidSystem

/-- The Kekulé structures of a benzenoid system, that is, the perfect matchings of its graph, as a
type.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, pp. 24–32 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
abbrev KekuleStructure (B : BenzenoidSystem) : Type :=
  {M : B.graph.Subgraph // M.IsPerfectMatching}

/-- The peak–valley path matrix $W$ of a benzenoid system for listings $P_0, \dots, P_{k-1}$ and
$Q_0, \dots, Q_{k-1}$ of vertices: $W_{ij}$ is the number of monotone walks from $P_i$ to $Q_j$.

Source: P. John and H. Sachs, *Calculating the numbers of perfect matchings and of spanning trees,
Pauling's orders, the characteristic polynomial, and the eigenvectors of a benzenoid system*, Topics
in Current Chemistry 153 (1990), 145–179, https://doi.org/10.1007/3-540-51505-4_22, Theorem 1 (not
read; unverified), as cited in B.-H. He, J. Langner, R. Podeszwa and H. A. Witek, *Can the
John–Sachs Theorem Be Extended to Clar Covers?*, MATCH Communications in Mathematical and in
Computer Chemistry 86 (2021), 141–163,
https://match.pmf.kg.ac.rs/electronic_versions/Match86/n1/match86n1_141-163.pdf, §2, p. 144, whose
matrix has as entries the numbers of Kekulé structures of the regions between the peaks and the
valleys; S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, p. 26 (not read; unverified), page from the book's subject
index, entries for the John–Sachs theorem and for monotonic paths,
https://doi.org/10.1007/978-3-662-00892-8. -/
noncomputable def peakValleyMatrix (B : BenzenoidSystem) {k : ℕ} (P Q : Fin k → B.Vertex) :
    Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => (B.monotonePathCount (P i) (Q j) : ℤ)

/-- The vertical lattice edge with index $t \ge 0$ to the right of the hexagon with label
$s = (a, b)$: the edge joining $(2(a + t + 1) - b, b)$ and $(2(a + t + 1) - b, b + 1)$.

Source: derived here. -/
def rayEdge (s : ℤ × ℤ) (t : ℕ) : Sym2 (ℤ × ℤ) :=
  s((2 * (s.1 + (t : ℤ) + 1) - s.2, s.2), (2 * (s.1 + (t : ℤ) + 1) - s.2, s.2 + 1))

/-- The lattice hexagon with label $s$ lies inside a closed walk $Z$ of a benzenoid system when
an odd number of the vertical lattice edges to the right of $s$, indexed as above, are edges
of $Z$.

Source: derived here. -/
def Encloses (B : BenzenoidSystem) {u : B.Vertex} (Z : B.graph.Walk u u) (s : ℤ × ℤ) : Prop :=
  Odd (Set.ncard {t : ℕ | rayEdge s t ∈ Z.edges.map (Sym2.map Subtype.val)})

/-- The vertices of a benzenoid system strictly inside a closed walk $Z$: the vertices that are
not on $Z$ and lie on a lattice hexagon inside $Z$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, pp. 24–32 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8, for the vertices inside a cycle; their description by
the lattice hexagons inside it is derived here. -/
def innerVertices (B : BenzenoidSystem) {u : B.Vertex} (Z : B.graph.Walk u u) : Set B.Vertex :=
  {v | v ∉ Z.support ∧ ∃ s : ℤ × ℤ, Encloses B Z s ∧ v.1 ∈ hexagonVertices s}

/-- The Hansen–Zheng constraint matrix $\mathbf A$ of a benzenoid system, with rows indexed by its
vertices and columns by the disjoint union of its hexagons and its edges: $\mathbf A_{v,s} = 1$
when $v$ is a vertex of the hexagon $s$, $\mathbf A_{v,e} = 1$ when $v$ is an end of the edge $e$,
and every other entry is $0$.

Source: P. Hansen and M. Zheng, *The Clar number of a benzenoid hydrocarbon and linear programming*,
Journal of Mathematical Chemistry 15 (1994), 93–107, https://doi.org/10.1007/bf01277551 (not read;
unverified), as cited in E. Bérczi-Kovács and A. Frank, *A network flow approach to a common
generalization of Clar and Fries numbers*, Discrete Mathematics 347 (2024), 114145,
https://doi.org/10.1016/j.disc.2024.114145, read as arXiv:2307.03285v2, §1, p. 2, where the matrix
is $[F, Q]$, with $F$ the incidence matrix of vertices and inner faces and $Q$ the incidence matrix
of vertices and edges. -/
def clarFriesMatrix (B : BenzenoidSystem) : Matrix B.Vertex (B.Hexagon ⊕ B.graph.edgeSet) ℤ :=
  Matrix.of fun v =>
    Sum.elim (fun s => if v.1 ∈ hexagonVertices s.1 then 1 else 0)
      (fun e => if v ∈ (e : Sym2 B.Vertex) then 1 else 0)

/-- The resonance graph $R(B)$, or $Z$-transformation graph, of a benzenoid system $B$: its
vertices are the Kekulé structures of $B$, two of them being adjacent when the symmetric
difference of their edge sets is the edge set of one hexagon of $B$.

Source: F. Zhang, X. Guo and R. Chen, *Z-transformation graphs of perfect matchings of hexagonal
systems*, Discrete Mathematics 72 (1988), 405–415, https://doi.org/10.1016/0012-365x(88)90233-6 (not
read; unverified), as cited in H. Zhang, *Z-transformation graphs of perfect matchings of plane
bipartite graphs: a survey*, MATCH Communications in Mathematical and in Computer Chemistry 56
(2006), 457–476, https://match.pmf.kg.ac.rs/electronic_versions/Match56/n3/match56n3_457-476.pdf,
Abstract and §1, p. 457, which states that this graph was introduced there for hexagonal systems,
two perfect matchings being adjacent when they differ only in a hexagon; Definition 3.1 there, §3,
p. 461. -/
def resonanceGraph (B : BenzenoidSystem) : SimpleGraph (KekuleStructure B) :=
  SimpleGraph.fromRel fun M₁ M₂ =>
    ∃ s ∈ B.hexagons, symmDiff M₁.1.edgeSet M₂.1.edgeSet = B.hexagonEdgeSet s

/-- The set $\mathcal H(G)$ of hexagons of a benzenoid system $B$ whose edges in the graph of $B$
all lie in the subgraph $G$.

Source: H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete
Applied Mathematics 69 (1996), 147–167, https://doi.org/10.1016/0166-218x(95)00081-2 (not read;
unverified), as cited in H. Zhang, W. C. Shiu and P. K. Sun, *A relation between Clar covering
polynomial and cube polynomial*, arXiv:1210.5322v1 (2012), §1, p. 2, which defines Clar covers of
subgraphs of a hexagonal system, formed of hexagons and edges; the set $\mathcal H(G)$ of the
hexagons of a subgraph is made explicit here. -/
def hexagonsOf (B : BenzenoidSystem) (G : B.graph.Subgraph) : Set (ℤ × ℤ) :=
  {s | s ∈ B.hexagons ∧ B.hexagonEdgeSet s ⊆ G.edgeSet}

/-- The vertices of a benzenoid system that are vertices of the hexagon with label $s$.

Source: derived here. -/
def hexagonVertexSet (B : BenzenoidSystem) (s : ℤ × ℤ) : Set B.Vertex :=
  {v | v.1 ∈ hexagonVertices s}

/-- The Clar covers of a subgraph $G$ of a benzenoid system $B$, recorded as pairs $(S, N)$: $S$
is a finite set of pairwise vertex-disjoint hexagons in $\mathcal H(G)$, and $N$ is a matching
contained in $G$ whose vertex set is exactly the set of vertices of $G$ lying on no hexagon of
$S$.

Source: H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete
Applied Mathematics 69 (1996), 147–167, https://doi.org/10.1016/0166-218x(95)00081-2 (not read;
unverified), as cited in H. Zhang, W. C. Shiu and P. K. Sun, *A relation between Clar covering
polynomial and cube polynomial*, arXiv:1210.5322v1 (2012), §1, p. 2, where a Clar cover of a
subgraph $G$ of a hexagonal system is a spanning subgraph of $G$ each of whose components is a
hexagon or an edge; its encoding by pairs is derived here. -/
abbrev ClarCover (B : BenzenoidSystem) (G : B.graph.Subgraph) : Type :=
  {C : Finset (ℤ × ℤ) × B.graph.Subgraph //
    (∀ s ∈ C.1, s ∈ hexagonsOf B G) ∧
    (∀ s ∈ C.1, ∀ t ∈ C.1, s ≠ t → Disjoint (hexagonVertices s) (hexagonVertices t)) ∧
    C.2 ≤ G ∧ C.2.IsMatching ∧
    C.2.verts = {v | v ∈ G.verts ∧ ∀ s ∈ C.1, v.1 ∉ hexagonVertices s}}

/-- The Clar covering polynomial $\zeta(G; x) = \sum_{k=0}^{h} c_k x^k$ of a subgraph $G$ of a
benzenoid system with $h$ hexagons, where $c_k$ is the number of Clar covers of $G$ with $k$
hexagons, taken to be $0$ if there were infinitely many.

Source: H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete
Applied Mathematics 69 (1996), 147–167, https://doi.org/10.1016/0166-218x(95)00081-2 (not read;
unverified), as cited in H. Zhang, W. C. Shiu and P. K. Sun, *A relation between Clar covering
polynomial and cube polynomial*, arXiv:1210.5322v1 (2012), §1, p. 2, Eq. (1), the sum of $z(H, k)
x^k$ with $z(H, k)$ the number of Clar covers with $k$ hexagons; the value $0$ for infinitely many
covers is a convention here. -/
noncomputable def clarCoveringPolynomial (B : BenzenoidSystem) (G : B.graph.Subgraph) : ℕ[X] :=
  ∑ k ∈ Finset.range (B.hexagons.card + 1),
    Polynomial.C (Nat.card {C : ClarCover B G // C.1.1.card = k}) * X ^ k

/-! ## D. Transfer matrices of catacondensed chains -/

/-- The transfer matrix $\mathsf L = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ of a linearly
annelated hexagon.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 6, pp. 59–82 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
def linearTransfer : Matrix (Fin 2) (Fin 2) ℕ :=
  !![1, 1; 0, 1]

/-- The transfer matrix $\mathsf A = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ of an
angularly annelated hexagon.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 6, pp. 59–82 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
def angularTransfer : Matrix (Fin 2) (Fin 2) ℕ :=
  !![1, 1; 1, 0]

/-- The transfer matrix $M_i$ of the hexagon $H_i$ in a numbering $H_0, H_1, \dots$ of hexagon
labels: $\mathsf L$ when $H_{i+1} + H_{i-1} = 2 H_i$ and $\mathsf A$ otherwise, where for $i = 0$
the index $i - 1$ is read as $0$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 6, pp. 59–82 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8, for the matrices of linear and angular annelation; the
test of collinear labels is derived here. -/
def annelationMatrix (H : ℕ → ℤ × ℤ) (i : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  if H (i + 1) + H (i - 1) = H i + H i then linearTransfer else angularTransfer

/-- The ordered product $M_m \cdots M_2 M_1$ of the transfer matrices of the hexagons
$H_1, \dots, H_m$, with the highest index on the left; for $m = 0$ it is the identity matrix.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 6, pp. 59–82 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
def transferProduct (H : ℕ → ℤ × ℤ) : ℕ → Matrix (Fin 2) (Fin 2) ℕ
  | 0 => 1
  | m + 1 => annelationMatrix H (m + 1) * transferProduct H m

/-! ## E. Straight cut segments -/

/-- The three directions $(1, 0)$, $(0, 1)$ and $(1, 1)$ of the dual triangular lattice of
hexagon labels.

Source: derived here. -/
def cutDirections : Finset (ℤ × ℤ) :=
  {(1, 0), (0, 1), (1, 1)}

/-- The hexagon label $s + t d$ for labels $s$, $d$ and an integer $t$.

Source: derived here. -/
def hexStep (s d : ℤ × ℤ) (t : ℤ) : ℤ × ℤ :=
  (s.1 + t * d.1, s.2 + t * d.2)

/-- The edges crossed by the cut segment of the straight run of hexagon labels
$s, s + d, \dots, s + m d$: the edges of the graph of a benzenoid system both of whose ends lie
on the hexagons $s + t d$ and $s + (t + 1) d$ for some integer $t$ with $-1 \le t \le m$.

Source: H. Sachs, *Perfect matchings in hexagonal systems*, Combinatorica 4 (1984), 89–99,
https://doi.org/10.1007/bf02579161 (not read; unverified), as cited in H. Lei, Y.-N. Yeh and
H. Zhang, *Anti-forcing numbers of perfect matchings of graphs*, Discrete Applied Mathematics 202
(2016), 95–105, https://doi.org/10.1016/j.dam.2015.08.024, read as arXiv:1406.3796v1, §4, Lemma 4.7,
p. 14, for a set of parallel edges of a hexagonal system, consecutive ones on a common hexagon and
the first and last on the boundary, which is an edge cut; Z. Che, *Existence of perfect matchings in
a plane bipartite graph*, Czechoslovak Mathematical Journal 60 (2010), 489–494,
https://doi.org/10.1007/s10587-010-0029-z, §2, for the cut segment and the edges it crosses; their
description by runs of hexagons is derived here. -/
def cutEdges (B : BenzenoidSystem) (d s : ℤ × ℤ) (m : ℕ) : Set (Sym2 B.Vertex) :=
  {e | e ∈ B.graph.edgeSet ∧ ∃ t : ℤ, -1 ≤ t ∧ t ≤ (m : ℤ) ∧
    ∀ v ∈ e, v.1 ∈ hexagonVertices (hexStep s d t) ∧ v.1 ∈ hexagonVertices (hexStep s d (t + 1))}

/-- The side $B_S$ of the cut with crossed edge set $S$, as above: the vertices reachable, in the
graph of the benzenoid system with the edges of $S$ deleted, from a black end of an edge of $S$.

Source: Z. Che, *Existence of perfect matchings in a plane bipartite graph*, Czechoslovak
Mathematical Journal 60 (2010), 489–494, https://doi.org/10.1007/s10587-010-0029-z, §2, where the
black bank of an orthogonal edge cut is the component, after the cut edges are deleted, that
contains the black vertices next to the cut segment. -/
def cutSide (B : BenzenoidSystem) (d s : ℤ × ℤ) (m : ℕ) : Set B.Vertex :=
  {v | ∃ e ∈ cutEdges B d s m, ∃ u ∈ e,
    IsBlack u.1 ∧ (B.graph.deleteEdges (cutEdges B d s m)).Reachable u v}

/-- The colour excess $n_{\mathrm b}(X) - n_{\mathrm w}(X)$ of a set $X$ of vertices of a
benzenoid system: the number of black vertices in $X$ minus the number of white vertices in $X$.

Source: H. Sachs, *Perfect matchings in hexagonal systems*, Combinatorica 4 (1984), 89–99,
https://doi.org/10.1007/bf02579161 (not read; unverified), as cited in Z. Che, *Existence of perfect
matchings in a plane bipartite graph*, Czechoslovak Mathematical Journal 60 (2010), 489–494,
https://doi.org/10.1007/s10587-010-0029-z, §2, Theorem 2.1, which bounds the number of black minus
the number of white vertices of a bank. -/
noncomputable def colourExcess (B : BenzenoidSystem) (X : Set B.Vertex) : ℤ :=
  (Set.ncard {v | v ∈ X ∧ IsBlack v.1} : ℤ) - Set.ncard {v | v ∈ X ∧ ¬ IsBlack v.1}

/-! ## F. Intervals of a graph -/

/-- The interval $I(a, b)$ of a graph: the vertices $x$ with $d(a, x) + d(x, b) = d(a, b)$, where
$d$ is the graph distance, taken to be $0$ between vertices in different components.

Source: H. Zhang, *Z-transformation graphs of perfect matchings of plane bipartite graphs: a
survey*, MATCH Communications in Mathematical and in Computer Chemistry 56 (2006), 457–476,
https://match.pmf.kg.ac.rs/electronic_versions/Match56/n3/match56n3_457-476.pdf, §6, p. 468, where
the interval of two vertices of a connected graph consists of the vertices on shortest paths between
them; the distance $0$ between components is a convention here. -/
def graphInterval {W : Type*} (G : SimpleGraph W) (a b : W) : Set W :=
  {x | G.dist a x + G.dist x b = G.dist a b}

/-! ## G. Alternating faces, Fries numbers and leapfrogs of cubic polyhedra -/

/-- A face $f$ of a cubic polyhedron is alternating for a subgraph $M$ of its graph when $f$ is a
face and every vertex of $f$ is adjacent in $M$ to some vertex of $f$.

Source: F. Kardoš, D. Král', J. Miškuf and J.-S. Sereni, *Fullerene graphs have exponentially
many perfect matchings*, Journal of Mathematical Chemistry 46 (2009), 443–447,
https://doi.org/10.1007/s10910-008-9471-7, read as arXiv:0801.1438v2 (§1, p. 2), for hexagonal
faces incident with three edges of a perfect matching (resonant hexagons); the condition on
vertices is derived here. -/
def IsAlternatingFace {V : Type*} (P : CubicPolyhedron V) (M : P.graph.Subgraph) (f : Finset V) :
    Prop :=
  f ∈ P.faces ∧ ∀ v ∈ f, ∃ w ∈ f, M.Adj v w

/-- The Fries number of a cubic polyhedron: the largest number of its faces that are alternating
for a single perfect matching of its graph, and $0$ when its graph has no perfect matching.

Source: D. Ye, Z. Qi and H. Zhang, *On $k$-resonant fullerene graphs*, SIAM Journal on Discrete
Mathematics 23 (2009), 1023–1044, https://doi.org/10.1137/080712763, read as arXiv:0801.1483v2, §1,
p. 2, where the Fries number of a fullerene graph is the largest number of hexagons alternating for
a single perfect matching; E. Bérczi-Kovács and A. Frank, *A network flow approach to a common
generalization of Clar and Fries numbers*, Discrete Mathematics 347 (2024), 114145,
https://doi.org/10.1016/j.disc.2024.114145, read as arXiv:2307.03285v2, §1, p. 2, for plane graphs
and their inner faces; the value $0$ without a perfect matching is a convention here. -/
noncomputable def CubicPolyhedron.friesNumber {V : Type*} (P : CubicPolyhedron V) : ℕ :=
  sSup {k | ∃ M : P.graph.Subgraph, M.IsPerfectMatching ∧
    Set.ncard {f : Finset V | IsAlternatingFace P M f} = k}

/-- The vertices of the leapfrog of a cubic polyhedron: the pairs $(\varphi, e)$ of a face
$\varphi$ and an edge $e$ of its graph with both ends in $\varphi$.

Source: derived here. -/
abbrev LeapfrogVertex {V : Type*} (P : CubicPolyhedron V) : Type _ :=
  {x : Finset V × Sym2 V // x.1 ∈ P.faces ∧ x.2 ∈ P.graph.edgeSet ∧ ∀ v ∈ x.2, v ∈ x.1}

/-- The leapfrog graph $L(P)$ of a cubic polyhedron $P$: the vertices $(\varphi, e)$ and
$(\varphi', e')$ are adjacent when $\varphi = \varphi'$ and the edges $e \ne e'$ share a vertex,
or when $e = e'$ and $\varphi \ne \varphi'$.

Source: P. W. Fowler and J. I. Steer, *The leapfrog principle: a rule for electron counts of carbon
clusters*, Journal of the Chemical Society, Chemical Communications (1987), 1403,
https://doi.org/10.1039/c39870001403 (not read; unverified), as cited in J. Berger and J. E. Avron,
*A classification scheme for toroidal molecules*, Journal of the Chemical Society, Faraday
Transactions 91 (1995), 4037, https://doi.org/10.1039/ft9959104037, read as arXiv:mtrl-th/9502001v2,
§5, p. 17, for the leapfrog operation, which multiplies the number of atoms by $3$; D. Ye, Z. Qi and
H. Zhang, *On $k$-resonant fullerene graphs*, SIAM Journal on Discrete Mathematics 23 (2009),
1023–1044, https://doi.org/10.1137/080712763, read as arXiv:0801.1483v2, §3, p. 4, which defines the
leapfrog of a fullerene graph by adding a vertex in each face, joining it to the vertices of that
face and taking the dual; the description by pairs of a face and an edge is derived here. -/
def leapfrogGraph {V : Type*} (P : CubicPolyhedron V) : SimpleGraph (LeapfrogVertex P) :=
  SimpleGraph.fromRel fun a b =>
    (a.1.1 = b.1.1 ∧ a.1.2 ≠ b.1.2 ∧ ∃ v : V, v ∈ a.1.2 ∧ v ∈ b.1.2) ∨
      (a.1.2 = b.1.2 ∧ a.1.1 ≠ b.1.1)

end Domains.Chemistry.BenzenoidsFullerenes
