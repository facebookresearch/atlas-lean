/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.RobinsonFouldsLCA
public import Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.SimpleGraph.BlockGraph
public import MathlibExt.Combinatorics.SimpleGraph.ClawFreeIndependencePoly

/-!
# Topological lassos for dendrograms

A hierarchy records a rooted tree up to leaf-preserving isomorphism. A simple graph on its
leaves records the cords on which distances are observed.
-/

namespace WantedExt.Biology.Phylogenetics.DendrogramLassos

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (internalClusters lcaCluster)
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (children internalNodes)

variable {X : Type*} [DecidableEq X] [Fintype X] (H : Finset (Finset X)) (L : SimpleGraph X)

/-- Height above the leaves. Edge lengths are parent height minus child height; only
internal edges must have strictly positive length. -/
private def ProperHeights (h : Finset X → ℝ) : Prop :=
  (∀ x : X, h {x} = 0) ∧ (∀ A ∈ internalNodes H, 0 ≤ h A) ∧
    StrictMonoOn h ↑(internalNodes H)

/-- Vertices are child clusters. A cord between two of them witnesses adjacency. -/
private def childEdgeGraph (v : Finset X) : SimpleGraph ↥(children H v) :=
  SimpleGraph.fromRel fun A B => ∃ x ∈ A.val, ∃ y ∈ B.val, L.Adj x y

private def HasCliqueBlocks : Prop := ∀ B, L.IsBlockSet B → L.IsClique B

/-- A covering family of cords for which agreement of leaf distances forces the same
hierarchy, for all proper equidistant weightings of the two trees. -/
private def IsLasso : Prop :=
  L.support = Set.univ ∧ ∀ K, IsHierarchy univ K → ∀ h k,
    ProperHeights H h → ProperHeights K k →
    (∀ x y, L.Adj x y → 2 * h (lcaCluster univ H {x, y}) = 2 * k (lcaCluster univ K {x, y})) →
    K = H

private def Distinguished : Prop :=
  Minimal (IsLasso H) L ∧ HasCliqueBlocks L ∧ L.IsClawFree

/-- The order is given by ranks. Extend the cluster marker map to singleton clusters
by taking the leaf itself; only proper interior subclusters consume markers. -/
private def FromMarkers : Prop :=
  ∃ rank : X ≃ Fin (Fintype.card X), ∃ f : Finset X → X,
    let available (A : Finset X) (x : X) :=
      x ∈ A ∧ ∀ B ∈ internalClusters univ H, B ⊂ A → f B ≠ x
    (∀ x, f {x} = x) ∧
    (∀ A ∈ internalClusters univ H, available A (f A) ∧
      ∀ x, available A x → rank (f A) ≤ rank x) ∧
    ∀ x y, L.Adj x y ↔ ∃ v ∈ internalNodes H, ∃ A ∈ children H v, ∃ B ∈ children H v,
      A ≠ B ∧ x = f A ∧ y = f B

open scoped Classical in
/-- **Block-graph structure of minimal topological lassos.** Let $H$ be the hierarchy of a
rooted phylogenetic tree without unary nodes on a finite leaf set $X$ of size at least three.
Let $L$ be a graph of cords covering $X$. A topological lasso determines the hierarchy from
the cord distances among all such trees with nonnegative equidistant edge lengths positive
on internal edges. The distance is twice the height of the last common ancestor.

The claims attributed to Huber and Kettleborough are:

* $L$ is a topological lasso exactly when at each interior vertex the graph joining children
  linked by a cord between their subtrees is complete.
* An inclusion-minimal such lasso is connected. At each interior vertex with $k$ children it
  has exactly one cord between each pair of child subtrees, and exactly $\binom{k}{2}$ cords
  with that last common ancestor. If all blocks are cliques, the last common ancestor of each
  block gives a bijection from blocks to interior vertices. Each block is isomorphic to the
  child-edge graph there. Bridges count as blocks.
* If a non-star tree has a minimal topological lasso, it has a distinguished one: a minimal
  topological lasso whose graph is a claw-free block graph.
* For a non-star tree, $L$ is distinguished exactly when some total order on $X$ gives it by
  joining all pairs of child representatives at every interior vertex. A leaf represents
  itself; each non-root interior cluster uses its least leaf not used as the marker of any
  strictly smaller interior cluster inside it.

Source: [K. T. Huber and G. Kettleborough, *Distinguished minimal topological lassos*
(§2, Theorem 3.1, Lemma 3.2, Proposition 3.3, Proposition 4.1, Theorem 4.2, Corollary 4.3,
Theorems 5.2 and 7.2) (not read; unverified)][huberKettleborough2013lassos]. -/
public theorem_wanted block_graph_structure (hX : 3 ≤ Fintype.card X)
    (hH : IsHierarchy univ H) (hL : L.support = Set.univ) :
    (IsLasso H L ↔ ∀ v ∈ internalNodes H, (childEdgeGraph H L v).IsClique Set.univ) ∧
    (Minimal (IsLasso H) L →
      L.Connected ∧
      (∀ v ∈ internalNodes H,
        {e ∈ L.edgeSet | lcaCluster univ H e.toFinset = v}.ncard = (children H v).card.choose 2 ∧
        ∀ A ∈ children H v, ∀ B ∈ children H v, A ≠ B →
          ∃! p : X × X, p.1 ∈ A ∧ p.2 ∈ B ∧ L.Adj p.1 p.2) ∧
      (HasCliqueBlocks L → ∃ b : ↥(internalNodes H) ≃ {B // L.IsBlockSet B},
        ∀ v, lcaCluster univ H (b v).val.toFinset = v.val ∧
          Nonempty (L.induce (b v).val ≃g childEdgeGraph H L v.val)) ∧
      ((internalClusters univ H).Nonempty → ∃ L' : SimpleGraph X, Distinguished H L')) ∧
    ((internalClusters univ H).Nonempty → (Distinguished H L ↔ FromMarkers H L))

end WantedExt.Biology.Phylogenetics.DendrogramLassos
