/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.AhoTreeCharacterization

/-!
# Truncating best match graphs

The vertices of a rooted tree are its clusters. Inclusion points towards the root, so a
cutoff on the path from a leaf to the root is a cluster containing that leaf. We use the
same last common ancestors and informative triples as the Aho tree characterization.

## References

* [A. Korchmaros, D. Schaller, M. Hellmuth and P. F. Stadler, *Quasi-best match graphs*
  (arXiv:2109.10235, Definitions 3.1–3.2 and Theorem 4.2)
  (not read; unverified)][korchmaros2023quasi].
-/

@[expose] public section

namespace Biology.Phylogenetics.QuasiBestMatch

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted

variable {α S : Type*}

/-- The out-neighbours of `x` in the colour class `s`. -/
def colourOutNeighbours (G : Digraph α) (σ : α → S) (x : α) (s : S) : Set α :=
  {y | G.Adj x y ∧ σ y = s}

/-- A forbidden triple `ab|b'` has distinct targets of the same colour, different from
that of `a`, and arcs from `a` to both targets. Both orders of the targets occur. -/
def forbiddenTriples (G : Digraph α) (σ : α → S) : Set (Triplet α) :=
  {t | σ t.x ≠ σ t.y ∧ σ t.y = σ t.z ∧ t.y ≠ t.z ∧ G.Adj t.x t.y ∧ G.Adj t.x t.z}

variable [DecidableEq α]

/-- Each cutoff is a vertex above or equal to `x`. The cutoff for the leaf's own colour
must be the leaf itself. -/
def IsTruncationMap (H : Finset (Finset α)) (σ : α → S) (u : α → S → Finset α) : Prop :=
  (∀ x s, u x s ∈ H ∧ x ∈ u x s) ∧ ∀ x, u x (σ x) = {x}

variable [Fintype α]

/-- Retain a best match precisely when its last common ancestor with the source leaf
is at or below the cutoff for the target colour. -/
noncomputable def quasiBestMatchGraph (H : Finset (Finset α)) (σ : α → S)
    (u : α → S → Finset α) : Digraph α where
  Adj x y := (bestMatchGraph H σ).Adj x y ∧ lcaCluster H x y ⊆ u x (σ y)

/-- A hierarchy on all leaves admits cutoffs that give exactly the arcs of `G`. -/
def QuasiExplains (H : Finset (Finset α)) (G : Digraph α) (σ : α → S) : Prop :=
  IsHierarchy Finset.univ H ∧
    ∃ u : α → S → Finset α, IsTruncationMap H σ u ∧ quasiBestMatchGraph H σ u = G

/-- Some rooted tree with a truncation map explains the coloured digraph. -/
def IsQuasiBestMatchGraph (G : Digraph α) (σ : α → S) : Prop :=
  ∃ H, QuasiExplains H G σ

/-- A tree on the full leaf set displays all informative triples and no forbidden triple. -/
def RespectsTriples (H : Finset (Finset α)) (G : Digraph α) (σ : α → S) : Prop :=
  IsHierarchy Finset.univ H ∧
    (∀ t ∈ informativeTriples G σ, DisplaysTriplet H t) ∧
    ∀ t ∈ forbiddenTriples G σ, ¬ DisplaysTriplet H t

/-- On any hierarchy, cutting off at the root for every other colour and at the leaf
for its own colour is a valid truncation and leaves the best match graph unchanged. -/
theorem root_truncation [DecidableEq S] {H : Finset (Finset α)}
    (hH : IsHierarchy Finset.univ H) (σ : α → S) :
    let u := fun x s => if σ x = s then ({x} : Finset α) else Finset.univ
    IsTruncationMap H σ u ∧ quasiBestMatchGraph H σ u = bestMatchGraph H σ := by
  dsimp only
  constructor
  · refine ⟨?_, by simp⟩
    intro x s
    dsimp only
    split
    · exact ⟨hH.2.2.1 x (Finset.mem_univ _), Finset.mem_singleton_self _⟩
    · exact ⟨hH.1, Finset.mem_univ _⟩
  · apply Digraph.ext
    funext x y
    apply propext
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    simp [h.1]

end Biology.Phylogenetics.QuasiBestMatch
