/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import MathlibExt.Combinatorics.SimpleGraph.BlockGraph
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card

/-!
# Definitions for reconstruction by reticulation edge deletion

Levels and sets of leaf-labelled subnetworks of binary tree-child networks.
-/

public section

namespace Domains.Biology.Phylogenetics.ReticulationDeletion

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

variable {m ℓ : ℕ}

/-- The nontrivial blobs of a finite digraph with exactly `k` reticulations: maximal
biconnected vertex sets of size at least three in the underlying simple graph, containing
exactly `k` vertices of indegree two in the digraph.

Source: [Y. Murakami et al., *Reconstructing Tree-Child Networks from Reticulate-Edge-Deleted
Subnetworks* (Definitions 3 and 5–6) (not read; unverified)][murakami2019reconstructing]. -/
def blobsAt (G : Digraph (Fin m)) (k : ℕ) : Set (Set (Fin m)) :=
  {B | G.toSimpleGraphInclusive.IsBlockSet B ∧ 3 ≤ B.ncard ∧
    {v | v ∈ B ∧ IsReticulation G v}.ncard = k}

theorem mem_blobsAt_iff {G : Digraph (Fin m)} {k : ℕ} {B : Set (Fin m)} :
    B ∈ blobsAt G k ↔ G.toSimpleGraphInclusive.IsBlockSet B ∧ 3 ≤ B.ncard ∧
      {v | v ∈ B ∧ IsReticulation G v}.ncard = k := Iff.rfl

/-- The largest number of indegree-two vertices in a nontrivial blob of a finite digraph,
or zero if there is no such blob.

Source: [Y. Murakami et al., *Reconstructing Tree-Child Networks from Reticulate-Edge-Deleted
Subnetworks* (Definitions 3 and 5–6) (not read; unverified)][murakami2019reconstructing]. -/
noncomputable def level (G : Digraph (Fin m)) : ℕ :=
  sSup {k | (blobsAt G k).Nonempty}

theorem level_def (G : Digraph (Fin m)) : level G = sSup {k | (blobsAt G k).Nonempty} := by
  unfold level
  rfl

/-- A set of ordered vertex pairs selects exactly one pair internal to each nontrivial blob
of maximum level and no other pairs. The requirement that the pairs are reticulation edges
is imposed by `deck`.

Source: [Y. Murakami et al., *Reconstructing Tree-Child Networks from Reticulate-Edge-Deleted
Subnetworks* (Definitions 5–6) (not read; unverified)][murakami2019reconstructing]. -/
def SelectsMaxBlobs (G : Digraph (Fin m)) (D : Set (Fin m × Fin m)) : Prop :=
  (∀ B ∈ blobsAt G (level G), ∃! e, e ∈ D ∧ e.1 ∈ B ∧ e.2 ∈ B) ∧
    ∀ e ∈ D, ∃ B ∈ blobsAt G (level G), e.1 ∈ B ∧ e.2 ∈ B

theorem selectsMaxBlobs_iff {G : Digraph (Fin m)} {D : Set (Fin m × Fin m)} :
    SelectsMaxBlobs G D ↔
      (∀ B ∈ blobsAt G (level G), ∃! e, e ∈ D ∧ e.1 ∈ B ∧ e.2 ∈ B) ∧
        ∀ e ∈ D, ∃ B ∈ blobsAt G (level G), e.1 ∈ B ∧ e.2 ∈ B := Iff.rfl

/-- For a binary tree-child network `N` with `ℓ` labelled leaves, the set of all presentations
of its proper subnetworks obtained by deleting a nonempty set `D` of arcs into reticulations,
at most one per reticulation. The predicate `allow` filters by `D` and the resulting level.
Both endpoints of every deleted arc are suppressed, dropping the root if it becomes unary.
The remaining vertices are numbered bijectively, preserving leaf labels. Two remaining vertices
are joined by an arc exactly when a nonempty directed path of undeleted arcs connects them
with only removed vertices in its interior. The result must be a binary network. Different
choices giving isomorphic subnetworks contribute the same set of presentations.

Source: [Y. Murakami et al., *Reconstructing Tree-Child Networks from Reticulate-Edge-Deleted
Subnetworks* (Definitions 3 and 5–6, Corollary 3)
(not read; unverified)][murakami2019reconstructing]. -/
def deck (N : LeafLabelled m ℓ) (allow : Set (Fin m × Fin m) → ℕ → Prop) :
    Set (Σ n, LeafLabelled n ℓ) :=
  {P | IsNetwork P.2.val.1 P.2.val.2.1 ∧
    ∃ D : Set (Fin m × Fin m), D.Nonempty ∧ D.InjOn Prod.snd ∧
      (∀ e ∈ D, N.val.1.Adj e.1 e.2 ∧ IsReticulation N.val.1 e.2) ∧
      allow D (level P.2.val.1) ∧
      ∃ f : Fin P.1 ↪ Fin m, (∀ i, f (P.2.val.2.2 i) = N.val.2.2 i) ∧
        (∀ v, v ∈ Set.range f ↔ ∀ e ∈ D, v ≠ e.1 ∧ v ≠ e.2) ∧
        let kept := fun u v => N.val.1.Adj u v ∧ (u, v) ∉ D
        ∀ a b, P.2.val.1.Adj a b ↔ ∃ w,
          Relation.ReflTransGen (fun u v => kept u v ∧ v ∉ Set.range f) (f a) w ∧ kept w (f b)}

theorem mem_deck_iff {N : LeafLabelled m ℓ} {allow : Set (Fin m × Fin m) → ℕ → Prop}
    {P : Σ n, LeafLabelled n ℓ} : P ∈ deck N allow ↔
    IsNetwork P.2.val.1 P.2.val.2.1 ∧
    ∃ D : Set (Fin m × Fin m), D.Nonempty ∧ D.InjOn Prod.snd ∧
      (∀ e ∈ D, N.val.1.Adj e.1 e.2 ∧ IsReticulation N.val.1 e.2) ∧
      allow D (level P.2.val.1) ∧
      ∃ f : Fin P.1 ↪ Fin m, (∀ i, f (P.2.val.2.2 i) = N.val.2.2 i) ∧
        (∀ v, v ∈ Set.range f ↔ ∀ e ∈ D, v ≠ e.1 ∧ v ≠ e.2) ∧
        let kept := fun u v => N.val.1.Adj u v ∧ (u, v) ∉ D
        ∀ a b, P.2.val.1.Adj a b ↔ ∃ w,
          Relation.ReflTransGen (fun u v => kept u v ∧ v ∉ Set.range f) (f a) w ∧ kept w (f b) :=
  Iff.rfl

end Domains.Biology.Phylogenetics.ReticulationDeletion
