/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TaxonDeletionGeneTreeProbRestrictClusters

/-!
# Tests for independent taxon deletion in the multispecies coalescent
-/

@[expose] public section

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.TaxonDeletion
open WantedExt.Biology.PopulationGenetics.TaxonDeletionWanted

private def threeTaxa : Finset (Fin 4) := {0, 1, 3}

private def prunedCaterpillar (x y : ℝ) : SpeciesTree 4 :=
  .node (.node (.leaf 0) (.leaf 1) (y + x)) (.leaf 3) 0

/-- Removing the third leaf of a four-taxon caterpillar adds the two internal lengths
and preserves the law of events on the resulting three-taxon gene trees. -/
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (E : Finset (Finset (Fin 4)) → Prop) [DecidablePred E] :
    geneTreeProb (caterpillar x y) (fun G => E (restrictClusters threeTaxa G)) =
      geneTreeProb (prunedCaterpillar x y) E := by
  apply geneTreeProb_restrictClusters
  · refine ⟨?_, ?_⟩
    · change ({0} + {1} + {2} + {3} : Multiset (Fin 4)) = Finset.univ.val
      decide
    · exact ⟨⟨⟨trivial, trivial, hy⟩, trivial, hx⟩, trivial⟩
  · have h0 : (0 : Fin 4) ∈ threeTaxa := by decide
    have h1 : (1 : Fin 4) ∈ threeTaxa := by decide
    have h2 : (2 : Fin 4) ∉ threeTaxa := by decide
    have h3 : (3 : Fin 4) ∈ threeTaxa := by decide
    simp [caterpillar, prunedCaterpillar, restrictTree, addRootLength, h0, h1, h2, h3]
