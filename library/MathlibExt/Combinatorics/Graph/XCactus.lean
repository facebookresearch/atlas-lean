/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

@[expose] public section

namespace MathlibExt.Combinatorics.Graph

open Sym2

/-- **Taxon-labeled cactus.** For a finite taxon set $X$, an $X$-cactus consists of a
finite connected simple graph $G$ and a map $\ell : X \to V(G)$. Each edge belongs
to at most one simple cycle, and every vertex of degree at most two belongs to the
image of $\ell$. Vertex numbers distinguish representatives, not isomorphism classes. -/
structure XCactus (X : Type*) [_hX : Finite X] where
  /-- **Number of vertices.** The graph has $n$ vertices, numbered from $0$ to $n-1$. -/
  vertexCount : ℕ
  /-- **Underlying graph.** The edges form a simple undirected graph on the numbered vertices. -/
  graph : SimpleGraph (Fin vertexCount)
  /-- **Taxon labels.** The map $\ell$ sends each taxon to the vertex carrying it. -/
  label : X → Fin vertexCount
  /-- **Connectedness.** The graph is nonempty and every pair of vertices is joined by a walk. -/
  connected : graph.Connected
  /-- **Cycle uniqueness.** Two simple cycles sharing an edge have the same set of edges. -/
  cycle_unique : ∀ (u v : Fin vertexCount) (p : graph.Walk u u) (q : graph.Walk v v),
    p.IsCycle → q.IsCycle → (∃ e, e ∈ p.edges ∧ e ∈ q.edges) →
      ∀ e, e ∈ p.edges ↔ e ∈ q.edges
  /-- **Labels at low degree.** If $\deg(v) \le 2$, then $\ell(x)=v$ for some $x \in X$. -/
  labeled_lowDegree : ∀ v, (graph.neighborSet v).ncard ≤ 2 → ∃ x, label x = v

/-- **Circular partitions of a cactus.** For a cactus on a finite taxon set $X$,
choose either a single cut edge or the edge set $E$ of a simple cycle. Delete the
chosen edges, and let $B_u$ be the set of taxa in the remaining component of $u$.
Record the unordered pair of blocks $\{B_u,B_v\}$ for each deleted edge $uv$.
The set of these pairs records a split by its sole pair, and a cyclic order by its
adjacent pairs, independently of the starting block and direction.
$\mathcal C(\mathcal N)$ is the set of all circular partitions so obtained. -/
def circularPartitions {X : Type*} [_hX : Finite X] (N : XCactus X) :
    Set (Set (Sym2 (Set X))) :=
  {P | ∃ E : Set (Sym2 (Fin N.vertexCount)),
    let H := N.graph.deleteEdges E
    let block (u : Fin N.vertexCount) : Set X := {x | H.Reachable u (N.label x)}
    ((∃ u v, N.graph.Adj u v ∧ E = {s(u, v)} ∧ ¬ H.Reachable u v) ∨
      (∃ (u : Fin N.vertexCount) (p : N.graph.Walk u u),
        p.IsCycle ∧ E = {e | e ∈ p.edges})) ∧
      P = {e | ∃ u v, s(u, v) ∈ E ∧ e = s(block u, block v)}}

/-- **Contraction order.** For cactuses on the same finite taxon set $X$,
$\mathcal A \le \mathcal B$ means that a possibly empty sequence of contractions
takes $\mathcal B$ to $\mathcal A$, up to label-preserving isomorphism. A proper
step identifies the ends of an edge not in a triangle, or all three vertices of
a triangle, and makes no other identifications. Labels follow the quotient map;
distinct image vertices are adjacent exactly when an original edge joins their
fibers. Bijective changes of vertex numbers are allowed. -/
def ContractionLE {X : Type*} [_hX : Finite X] (A B : XCactus X) : Prop :=
  Relation.ReflTransGen
    (fun (P Q : XCactus X) =>
      ∃ f : Fin P.vertexCount → Fin Q.vertexCount,
        Function.Surjective f ∧
        (∀ x, f (P.label x) = Q.label x) ∧
        (∀ a b, Q.graph.Adj a b ↔
          a ≠ b ∧ ∃ u v, P.graph.Adj u v ∧ f u = a ∧ f v = b) ∧
        (Function.Injective f ∨
          ∃ S : Set (Fin P.vertexCount),
            (∃ u v, P.graph.Adj u v ∧
              ((S = {u, v} ∧ ¬ ∃ w, P.graph.Adj u w ∧ P.graph.Adj v w) ∨
                (∃ w, S = {u, v, w} ∧ P.graph.Adj u w ∧ P.graph.Adj v w))) ∧
            (∀ u v, f u = f v ↔ u = v ∨ (u ∈ S ∧ v ∈ S)))) B A

end MathlibExt.Combinatorics.Graph
