/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Combinatorics.SimpleGraph.BlockGraph

/-!
# Decomposing a phylogenetic network by incompatible clusters

Switching to a tree determines which taxa an edge represents. The block containing the edge,
however, is always computed in the original network, before switching.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.ClusterDecomposition

variable {X : Type*}

/-- The incompatibility graph has the members of `𝒞` as vertices. Two are adjacent when they
intersect and neither contains the other. -/
def incompatibilityGraph (𝒞 : Set (Set X)) : SimpleGraph 𝒞 :=
  SimpleGraph.fromRel fun A B : 𝒞 =>
    ¬ (Disjoint A.val B.val ∨ A.val ⊆ B.val ∨ B.val ⊆ A.val)

open Classical in
/-- A finite rooted acyclic digraph with its leaves labelled bijectively by the taxa `X`.
There are no degree restrictions. Numbering the vertices lets the two networks in the
decomposition theorem have different vertex sets. -/
structure Network (X : Type*) where
  /-- Number of vertices, including the root and leaves. -/
  size : ℕ
  /-- Arcs point from parent to child. -/
  graph : Digraph (Fin size)
  /-- The distinguished root. -/
  root : Fin size
  /-- No directed cycle is allowed. -/
  acyclic : graph.IsAcyclic
  /-- Every vertex is below the root, allowing the length-zero path. -/
  reachable : ∀ v, Relation.ReflTransGen graph.Adj root v
  /-- Each taxon names one leaf and each leaf has one name. -/
  leaf : X ≃ ↥graph.leaves

namespace Network

variable (N : Network X)

open Classical in
/-- Reticulation number of the subgraph induced by `B`. Only parents inside `B` count.
Subtracting one in `ℕ` gives zero for vertices of indegree zero as well as one. -/
noncomputable def reticulationNumber (B : Set (Fin N.size)) : ℕ :=
  ∑ v ∈ B.toFinset, ((N.graph.parentsOf v ∩ B.toFinset).card - 1)

/-- Level at most `k`: every block of the underlying undirected graph has reticulation
number at most `k`. A bridge forms a block on its two endpoints. -/
def HasLevel (k : ℕ) : Prop :=
  ∀ B, N.graph.toSimpleGraphInclusive.IsBlockSet B → N.reticulationNumber B ≤ k

/-- The edge `e` represents `C` in some switching. A spanning rooted subtree keeps the sole
incoming edge at each non-root of indegree one and exactly one incoming edge at each
reticulation. The taxa counted are the original labelled leaves reachable from the head of
`e` in that tree, including the head itself if labelled. -/
def RepresentsAt (C : Set X) (e : Fin N.size × Fin N.size) : Prop :=
  ∃ T : Digraph (Fin N.size), T ≤ N.graph ∧ T.IsRootedTree N.root ∧ T.Adj e.1 e.2 ∧
    C = {x | Relation.ReflTransGen T.Adj e.2 (N.leaf x).val}

/-- Each cluster in `𝒞` has a representing edge, possibly under a different switching for
each cluster. -/
def Represents (𝒞 : Set (Set X)) : Prop :=
  ∀ C ∈ 𝒞, ∃ e, N.RepresentsAt C e

/-- One simultaneous choice of representing edges for `𝒞` witnesses the decomposition:
two chosen edges are in a common block of `N` exactly when their clusters are connected in
the incompatibility graph. Block membership of an edge means both endpoints belong. -/
def HasDecomposition (𝒞 : Set (Set X)) : Prop :=
  ∃ ε : 𝒞 → Fin N.size × Fin N.size, (∀ C, N.RepresentsAt C.val (ε C)) ∧
    ∀ C D : 𝒞, (∃ B, N.graph.toSimpleGraphInclusive.IsBlockSet B ∧
      (ε C).1 ∈ B ∧ (ε C).2 ∈ B ∧ (ε D).1 ∈ B ∧ (ε D).2 ∈ B) ↔
        (incompatibilityGraph 𝒞).Reachable C D

end Network

/-- **Level-`k` decomposition theorem.** Let `𝒞` be any family of proper subsets of a finite
taxon set `X`, with no nonemptiness condition. If a network on `X` with reticulation number
at most `k` in each block represents every member of `𝒞` in the softwired sense, then there
is such a network with a choice of representing edges whose common-block relation agrees
exactly with connectivity in the incompatibility graph of `𝒞`.

Source: [L. van Iersel, S. Kelk, R. Rupp and D. Huson, *Phylogenetic networks do not need to
be complex: using fewer reticulations to represent conflicting clusters*
(§2 and §3, Theorem 1) (not read; unverified)][vanIersel2010phylogenetic]. -/
public theorem_wanted exists_network_with_decomposition (X : Type*) [Finite X]
    (𝒞 : Set (Set X)) (k : ℕ) (h𝒞 : ∀ C ∈ 𝒞, C ⊂ Set.univ) :
    (∃ N : Network X, N.HasLevel k ∧ N.Represents 𝒞) →
      ∃ N : Network X, N.HasLevel k ∧ N.HasDecomposition 𝒞

end WantedExt.Biology.Phylogenetics.ClusterDecomposition
