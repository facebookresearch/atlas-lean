/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.MatrixRepresentationParsimony

/-!
# Tests for matrix representation with parsimony

The nontrivial splits of a graph without edges, the split set of a tree given as a graph as an
unrooted tree on four taxa, the parsimony score of a character with its two states exchanged, and
the matrix-representation score of a profile of three star trees on four taxa.
-/

open Finset
open Domains.Biology.Phylogenetics.ConsensusMonotonicityUnrooted
  (UnrootedTree IsTreeSplits isTreeSplits_iff)
open Domains.Biology.Phylogenetics.MatrixRepresentationParsimony
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted (charLength)

namespace DomainsTest.Biology.Phylogenetics.MatrixRepresentationParsimony

/-- A graph without edges, with the four taxa placed at any vertices, has no nontrivial split. -/
example {V : Type} (ℓ : Fin 4 → V) : graphSplits (⊥ : SimpleGraph V) ℓ = ∅ := by
  ext A
  simp [mem_graphSplits]

/-- The nontrivial splits of a tree given as a graph, with four taxa placed at its vertices, are
the split set of an unrooted tree on the four taxa. -/
example {V : Type} (G : SimpleGraph V) (hG : G.IsTree) (ℓ : Fin 4 → V) :
    ∃ T : UnrootedTree (Fin 4), T.1 = graphSplits G ℓ :=
  ⟨⟨graphSplits G ℓ, isTreeSplits_graphSplits hG ℓ⟩, rfl⟩

/-- On a graph with finitely many vertices and four taxa placed at them, a binary character with
its two states exchanged twice has the parsimony score of the character. -/
example {V : Type} [Fintype V] (G : SimpleGraph V) (ℓ : Fin 4 → V) (χ : Fin 4 → Bool) :
    charLength G ℓ (fun x => !!χ x) = charLength G ℓ χ := by
  rw [charLength_not G ℓ (fun x => !χ x), charLength_not]

/-- The star tree on four taxa: no nontrivial split. -/
def star4 : UnrootedTree (Fin 4) :=
  ⟨∅, isTreeSplits_iff.mpr (by simp)⟩

/-- The matrix-representation score of the profile of three star trees on four taxa is zero on
every graph with finitely many vertices and the four taxa placed at them. -/
example {V : Type} [Fintype V] (G : SimpleGraph V) (ℓ : Fin 4 → V) :
    mrpScore (fun _ : Fin 3 => star4) G ℓ = 0 := by
  simp [mrpScore_def, star4]

end DomainsTest.Biology.Phylogenetics.MatrixRepresentationParsimony
