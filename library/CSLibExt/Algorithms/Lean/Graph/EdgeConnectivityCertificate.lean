/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Kruskal

/-!
# Sparse k-edge-connectivity certificates and forest decompositions

This module defines, for the finite multigraphs of `Cslib.Algorithms.Lean.Kruskal`, the local edge
connectivity `Cslib.Algorithms.Lean.EdgeConnectivityCertificate.edgeConnectivity`, the
k-edge-connectivity certificates `IsEdgeConnectivityCertificate`, the deletion of edges
`deleteEdges`, the forest decompositions `IsForestDecomposition`, and the union `forestUnion` of
the first forests of a sequence.
-/

public section

namespace Cslib.Algorithms.Lean.EdgeConnectivityCertificate

open Kruskal

/-- **Local edge connectivity.** For a list $L$ of validated edges on the vertices
$\{0, \dots, n-1\}$, read as a multigraph, and vertices $x$ and $y$, the local edge connectivity
$\lambda_L(x, y)$ is the least natural number $c$ such that deleting $c$ edges of $L$ leaves $x$
and $y$ not connected: some sublist of $L$ with $c$ fewer edges does not connect $x$ and $y$, in
the sense of connectivity by an edge list. When $x = y$, no deletion separates them and the value
is $0$. The local edge connectivity, which the repository page uses without defining it, is
introduced here.

Source: the repository page
[Sparse k-edge-connectivity certificates and forest decompositions](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/cactus-representation-and-sparse-certificates/sparse-k-edge-connectivity-certificate.md),
where $\lambda_H(x, y)$ and $\lambda_G(x, y)$ appear in the certificate condition. -/
noncomputable def edgeConnectivity {n : ℕ} (edges : List (WeightedEdge n)) (x y : Fin n) : ℕ :=
  sInf {c | ∃ rest : List (WeightedEdge n), rest.Sublist edges ∧
    edges.length = rest.length + c ∧ ¬Connected rest x y}

theorem edgeConnectivity_def {n : ℕ} (edges : List (WeightedEdge n)) (x y : Fin n) :
    edgeConnectivity edges x y = sInf {c | ∃ rest : List (WeightedEdge n), rest.Sublist edges ∧
      edges.length = rest.length + c ∧ ¬Connected rest x y} := by
  rw [edgeConnectivity]

/-- **k-edge-connectivity certificates.** Let $G$ be a finite weighted multigraph on the vertices
$\{0, \dots, n-1\}$ and $k$ a natural number. A list $H$ of validated edges is a
$k$-edge-connectivity certificate of $G$ when $H$ is a sublist of the valid edges of $G$, so a
spanning subgraph of $G$, and $\lambda_H(x, y) \ge \min\{\lambda_G(x, y), k\}$ for all distinct
vertices $x$ and $y$. Here $\lambda_H$ and $\lambda_G$ are the local edge connectivities of $H$ and
of the valid edges of $G$. The page takes $k \ge 1$; for $k = 0$ every spanning subgraph is a
certificate.

Source: as defined on the repository page
[Sparse k-edge-connectivity certificates and forest decompositions](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/cactus-representation-and-sparse-certificates/sparse-k-edge-connectivity-certificate.md),
which gives no full reference for its first source and credits Hiroshi Nagamochi and Toshihide
Ibaraki, *A Linear-Time Algorithm for Finding a Sparse k-Connected Spanning Subgraph of a
k-Connected Graph*, Algorithmica (1992) (not read; unverified), and [C. Chekuri and C. Xu,
*Computing Minimum Cuts in Hypergraphs* (Section 1.1)][chekuri1607hypergraphv3] (not read;
unverified). -/
def IsEdgeConnectivityCertificate {n : ℕ} (graph : Graph n) (k : ℕ)
    (certificate : List (WeightedEdge n)) : Prop :=
  certificate.Sublist (validEdges graph) ∧ ∀ x y : Fin n, x ≠ y →
    min (edgeConnectivity (validEdges graph) x y) k ≤ edgeConnectivity certificate x y

theorem isEdgeConnectivityCertificate_iff {n : ℕ} (graph : Graph n) (k : ℕ)
    (certificate : List (WeightedEdge n)) :
    IsEdgeConnectivityCertificate graph k certificate ↔
      certificate.Sublist (validEdges graph) ∧ ∀ x y : Fin n, x ≠ y →
        min (edgeConnectivity (validEdges graph) x y) k ≤ edgeConnectivity certificate x y :=
  Iff.rfl

/-- **Deleting edges.** Let $G$ be a finite weighted multigraph on the vertices
$\{0, \dots, n-1\}$, given by its list of input edges, and let $D$ be a list of validated edges.
The graph $G - D$ keeps the input list of $G$, except that every input edge whose ordinal is the
ordinal of an edge of $D$ gets the first endpoint $n$, so that it is no longer valid; the other
input edges keep their ordinals. The valid edges of $G - D$ are the valid edges of $G$ whose
ordinals are not ordinals of edges of $D$. This encoding of edge deletion, in which deleted edges
get the first endpoint $n$ so that they turn invalid while the other edges keep their ordinals, is
introduced here.

Source: as defined on the repository page
[Sparse k-edge-connectivity certificates and forest decompositions](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/cactus-representation-and-sparse-certificates/sparse-k-edge-connectivity-certificate.md)
(the graphs $G - (E(F_1) \cup \dots \cup E(F_{i-1}))$ of a forest decomposition), which credits
[K. Kawarabayashi and M. Thorup, *Deterministic Edge Connectivity in Near-Linear Time*
(Section 6.2)][kawarabayashi1411connectivityv5] (not read; unverified). -/
def deleteEdges {n : ℕ} (graph : Graph n) (deleted : List (WeightedEdge n)) : Graph n where
  rawEdges := graph.rawEdges.zipIdx.map fun p =>
    if p.2 ∈ deleted.map WeightedEdge.ordinal then { p.1 with source := n } else p.1

private theorem ordinal_of_decodeAt {n o : ℕ} {e : RawEdge} {d : WeightedEdge n}
    (h : decodeAt n o e = some d) : d.ordinal = o := by
  unfold decodeAt at h
  split_ifs at h
  cases h
  rfl

private theorem validEdgesFrom_delete {n : ℕ} (S : List ℕ) (L : List RawEdge) (o : ℕ) :
    validEdgesFrom n o ((L.zipIdx o).map fun p =>
        if p.2 ∈ S then { p.1 with source := n } else p.1) =
      (validEdgesFrom n o L).filter fun e => e.ordinal ∉ S := by
  induction L generalizing o with
  | nil => rfl
  | cons e L ih =>
    rw [List.zipIdx_cons, List.map_cons]
    by_cases hS : o ∈ S
    · have hnone : decodeAt n o { e with source := n } = none := by simp [decodeAt]
      simp only [hS, ↓reduceIte, validEdgesFrom, hnone, ih (o + 1)]
      cases hd : decodeAt n o e with
      | none => rfl
      | some d =>
        rw [List.filter_cons_of_neg (by simpa [ordinal_of_decodeAt hd] using hS)]
    · simp only [hS, ↓reduceIte, validEdgesFrom, ih (o + 1)]
      cases hd : decodeAt n o e with
      | none => rfl
      | some d =>
        rw [List.filter_cons_of_pos (by simpa [ordinal_of_decodeAt hd] using hS)]

theorem validEdges_deleteEdges {n : ℕ} (graph : Graph n) (deleted : List (WeightedEdge n)) :
    validEdges (deleteEdges graph deleted) =
      (validEdges graph).filter fun e => e.ordinal ∉ deleted.map WeightedEdge.ordinal :=
  validEdgesFrom_delete _ graph.rawEdges 0

/-- **Forest decompositions.** Let $G$ be a finite weighted multigraph on the vertices
$\{0, \dots, n-1\}$. A sequence $F_1, F_2, \dots$ of lists of validated edges, indexed here from
$0$, is a forest decomposition of $G$ when every $F_i$ is a spanning forest, in the sense of the
Kruskal module, of the graph obtained from $G$ by deleting the edges of $F_1, \dots, F_{i-1}$: a
maximal spanning forest of $G - (E(F_1) \cup \dots \cup E(F_{i-1}))$. In particular $F_1$ is a
maximal spanning forest of $G$.

Source: as defined on the repository page
[Sparse k-edge-connectivity certificates and forest decompositions](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/cactus-representation-and-sparse-certificates/sparse-k-edge-connectivity-certificate.md),
which gives no full reference for its first and third sources and credits Hiroshi Nagamochi and
Toshihide Ibaraki, *A Linear-Time Algorithm for Finding a Sparse k-Connected Spanning Subgraph of a
k-Connected Graph*, Algorithmica (1992) (not read; unverified), [K. Kawarabayashi and M. Thorup,
*Deterministic Edge Connectivity in Near-Linear Time*
(Section 6.2)][kawarabayashi1411connectivityv5] (not read; unverified), and D. Panigrahi, Duke
COMPSCI 590.1 Graph Algorithms, Lecture 7 (2015), Definition 4 (not read; unverified). -/
def IsForestDecomposition {n : ℕ} (graph : Graph n) (forests : ℕ → List (WeightedEdge n)) :
    Prop :=
  ∀ i, IsSpanningForest (deleteEdges graph ((List.range i).flatMap forests)) (forests i)

theorem isForestDecomposition_iff {n : ℕ} (graph : Graph n)
    (forests : ℕ → List (WeightedEdge n)) :
    IsForestDecomposition graph forests ↔
      ∀ i, IsSpanningForest (deleteEdges graph ((List.range i).flatMap forests)) (forests i) :=
  Iff.rfl

/-- **Union of the first forests.** For a sequence $F_1, F_2, \dots$ of lists of validated edges,
indexed here from $0$, and a natural number $k$, the union $G_k = F_1 \cup \dots \cup F_k$ is the
concatenation of the first $k$ lists of the sequence.

Source: as defined on the repository page
[Sparse k-edge-connectivity certificates and forest decompositions](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/cactus-representation-and-sparse-certificates/sparse-k-edge-connectivity-certificate.md),
which gives no full reference for its first source and credits Hiroshi Nagamochi and Toshihide
Ibaraki, *A Linear-Time Algorithm for Finding a Sparse k-Connected Spanning Subgraph of a
k-Connected Graph*, Algorithmica (1992) (not read; unverified). -/
def forestUnion {n : ℕ} (forests : ℕ → List (WeightedEdge n)) (k : ℕ) : List (WeightedEdge n) :=
  (List.range k).flatMap forests

theorem forestUnion_def {n : ℕ} (forests : ℕ → List (WeightedEdge n)) (k : ℕ) :
    forestUnion forests k = (List.range k).flatMap forests := by
  rw [forestUnion]

end Cslib.Algorithms.Lean.EdgeConnectivityCertificate
