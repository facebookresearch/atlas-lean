/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.RobinsonFouldsLCA

/-!
# Edit distance on node-labeled trees

The same hierarchy represents a rooted tree on `L` and an unrooted tree with one more
leaf, the reference taxon attached to the root. In the unrooted interpretation **every**
cluster indexes one edge, by its side away from that taxon. In particular `L` indexes the
reference taxon's pendant edge. Internal vertices in both interpretations are precisely
the nonsingleton clusters, including `L` when it is not a singleton.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (UnrootedBinaryTree IsBinaryHierarchy
  clusterSet)
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy rfDist)
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (internalClusters)
open scoped ENat

variable {X Λ : Type} [DecidableEq X] {L : Finset X}

-- Clusters give canonical vertex names. There is no label data outside internal vertices.
structure Tree (L : Finset X) (Λ : Type) where
  clusters : Finset (Finset X)
  hierarchy : IsHierarchy L clusters
  label : Finset X → Option Λ
  labeled : ∀ C, label C ≠ none ↔ C ∈ clusters ∧ 2 ≤ C.card

namespace Tree

-- The endpoints of the edge indexed by C are C and its immediate strict superset P.
-- The merged vertex retains P's cluster and label. All other surviving labels stay fixed.
def Contracts (T : Tree L Λ) (C : Finset X) (U : Tree L Λ) : Prop :=
  C ∈ internalClusters L T.clusters ∧
  (∃ P, IsLeast {D | D ∈ T.clusters ∧ C ⊂ D} P ∧ T.label C = T.label P) ∧
  U.clusters = T.clusters.erase C ∧ ∀ D ≠ C, U.label D = T.label D

-- A flip changes exactly one internal label, with no change of topology.
def Flips (T U : Tree L Λ) : Prop :=
  T.clusters = U.clusters ∧ ∃! C, T.label C ≠ U.label C

-- The reverse of a contraction is an extension. The new proper subcluster of P groups
-- at least two but not all of P's former children, with the same label as P.
def editGraph (L : Finset X) (Λ : Type) : SimpleGraph (Tree L Λ) :=
  SimpleGraph.fromRel fun T U => (∃ C, T.Contracts C U) ∨ T.Flips U

-- Shortest edit length, with infinity for an unreachable pair.
noncomputable def δ (T U : Tree L Λ) : ℕ∞ := (editGraph L Λ).edist T U

def internalCount (T : Tree L Λ) : ℕ :=
  (T.clusters.filter fun C => 2 ≤ C.card).card

def badEdges (T U : Tree L Λ) : Finset (Finset X) :=
  internalClusters L T.clusters \ U.clusters

-- S has edges on both sides of the cut at C: a strict descendant edge and an edge
-- outside the descendant branch. Neither witness can be C itself.
def Straddles (S : Finset (Finset X)) (C : Finset X) : Prop :=
  (∃ A ∈ S, A ⊂ C) ∧ ∃ B ∈ S, ¬ B ⊆ C

-- A nonempty connected edge set: it contains every edge separating two of its edges.
def Subtree (T : Tree L Λ) (S : Finset (Finset X)) : Prop :=
  S.Nonempty ∧ S ⊆ T.clusters ∧ ∀ C ∈ T.clusters, Straddles S C → C ∈ S

-- In a subtree the straddled edges are internal and the others terminal. The terminal
-- edges of a bad subtree are therefore exactly the members of S ∩ U.clusters.
def BadSubtree (T U : Tree L Λ) (S : Finset (Finset X)) : Prop :=
  T.Subtree S ∧ ∀ C ∈ S, Straddles S C ↔ C ∉ U.clusters

end Tree

open Tree (δ)

/-- Briand et al. give the following claims for finite phylogenetic trees with a fixed leaf
set and a finite alphabet of internal labels. A hierarchy on $L$ represents either a rooted
tree without unary nodes or an unrooted tree with an extra reference leaf. Each edit costs
one: merge equal-labeled internal neighbors, split off a new equally labeled child carrying
at least two but not all children, or change one internal label.

* Within either type the minimum edit length is finite and is a metric. With a single
  possible label it is the clade symmetric difference, equivalently the split symmetric
  difference with the extra leaf, in particular the ordinary Robinson–Foulds distance on
  unrooted binary trees.
* In unrooted trees an edge is bad if the other tree lacks its split. For each maximal
  subtree with bad internal and shared terminal edges, its terminal splits span a unique
  subtree in the other tree, again maximal of this kind with the same terminal splits.
* With two possible labels, contracting any bad edge with equally labeled ends in the first
  unrooted tree reduces the distance by one. For two unrooted trees with $n$ internal nodes
  each and $e,e'$ internal bad edges respectively, the distance is at most $e+e'+n$.
  For binary trees $e=e'$.
* A shortest path can lose a split shared by its endpoints.

Source: [S. Briand, C. Dessimoz, N. El-Mabrouk, M. Lafond and G. Lobinska,
*A generalized Robinson–Foulds distance for labeled trees* (Definition 1 and Lemmas 1–5)
(not read; unverified)][briand2020labeledRF]. -/
theorem_wanted labeledTreeEditDistance :
    (∀ {X Λ : Type} [DecidableEq X] [Finite Λ] {L : Finset X} (T U V : Tree L Λ),
      δ T U ≠ ⊤ ∧ (δ T U = 0 ↔ T = U) ∧ δ T U = δ U T ∧ δ T V ≤ δ T U + δ U V) ∧
    (∀ {X : Type} [DecidableEq X] {L : Finset X} (T U : Tree L Unit),
      δ T U = Domains.Biology.Phylogenetics.RobinsonFouldsLCA.rfDist L T.clusters U.clusters) ∧
    (∀ {X : Type} [Fintype X] [DecidableEq X] (a : X) (T U : UnrootedBinaryTree X)
      (R S : Tree (Finset.univ.erase a) Unit), R.clusters = clusterSet T a →
      S.clusters = clusterSet U a → δ R S = rfDist a T U) ∧
    (∀ {X Λ : Type} [DecidableEq X] [Finite Λ] {L : Finset X} (T U : Tree L Λ) S,
      Maximal (T.BadSubtree U) S →
      ∃! R, IsLeast {W | U.Subtree W ∧ S ∩ U.clusters ⊆ W} R ∧
        Maximal (U.BadSubtree T) R ∧ R ∩ T.clusters = S ∩ U.clusters) ∧
    (∀ {X Λ : Type} [DecidableEq X] [Fintype Λ] {L : Finset X}, Fintype.card Λ = 2 →
      (∀ (T U V : Tree L Λ) C, C ∈ T.badEdges U → T.Contracts C V → δ T U = δ V U + 1) ∧
      (∀ T U : Tree L Λ, T.internalCount = U.internalCount →
        δ T U ≤ ↑((T.badEdges U).card + (U.badEdges T).card + T.internalCount)) ∧
      (∀ T U : Tree L Λ, IsBinaryHierarchy L T.clusters → IsBinaryHierarchy L U.clusters →
        (T.badEdges U).card = (U.badEdges T).card)) ∧
    (∃ (m k : ℕ) (T U V : Tree (Finset.univ : Finset (Fin m)) (Fin k)),
      ¬ T.clusters ∩ U.clusters ⊆ V.clusters ∧ δ T U = δ T V + δ V U)

end WantedExt.Biology.Phylogenetics.LabeledRobinsonFoulds
