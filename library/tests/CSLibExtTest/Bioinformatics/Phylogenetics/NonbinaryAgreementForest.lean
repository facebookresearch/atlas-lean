/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Bioinformatics.Phylogenetics.NonbinaryAgreementForest

/-! # Tests for agreement forests with polytomies -/

open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Bioinformatics.Phylogenetics.NonbinaryAgreementForest

namespace NonbinaryAgreementForestTest

private def taxa : Finset ℕ := {0, 1, 2, 3}

private def star : Tree taxa 4 where
  fresh := by decide
  clusters := {insert 4 taxa, taxa, {0}, {1}, {2}, {3}, {4}}
  hierarchy := by unfold IsHierarchy; decide
  original := by decide

private def cherry : Tree taxa 4 where
  fresh := by decide
  clusters := insert {0, 1} star.clusters
  hierarchy := by unfold IsHierarchy; decide
  original := by decide

private def crossing : Tree taxa 4 where
  fresh := by decide
  clusters := insert {0, 2} star.clusters
  hierarchy := by unfold IsHierarchy; decide
  original := by decide

-- A strict refinement is allowed, but crossing clusters are not.
example : star.restriction taxa ≠ cherry.restriction taxa ∧
    HasCommonRefinement star cherry taxa := by
  rw [hasCommonRefinement_iff star cherry (by decide : taxa.Nonempty) (by decide)]
  decide

example : ¬ HasCommonRefinement cherry crossing taxa := by
  rw [hasCommonRefinement_iff cherry crossing (by decide : taxa.Nonempty) (by decide)]
  decide

private def forest : Finpartition (insert 4 taxa) where
  parts := {{0, 1, 4}, {2, 3}}
  supIndep := by rw [Finset.supIndep_pair (by decide)]; decide
  sup_parts := by decide
  bot_notMem := by decide

-- Both spans visit the centre of the star, but no edge is used twice.
example : IsAgreementForest star cherry forest := by
  constructor
  · intro F hF
    rw [hasCommonRefinement_iff star cherry (forest.nonempty_of_mem_parts hF) (forest.le hF)]
    change F ∈ ({{0, 1, 4}, {2, 3}} : Finset (Finset ℕ)) at hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl <;> decide
  · decide

-- The edge above the cherry {0,2} would be used by both parts.
example : ¬ IsAgreementForest star crossing forest := by
  intro h
  exact (by decide : ¬ Disjoint (crossing.spanEdges {0, 1, 4}) (crossing.spanEdges {2, 3}))
    (h.2 _ (by decide) _ (by decide) (by decide)).2

private def rootPart : forest.parts := ⟨{0, 1, 4}, by decide⟩
private def otherPart : forest.parts := ⟨{2, 3}, by decide⟩

example : (inheritanceGraph star cherry forest).Adj rootPart otherPart ∧
    ¬ (inheritanceGraph star cherry forest).Adj otherPart rootPart := by
  simp only [inheritanceGraph]
  decide

-- In the second tree the root of the {2,3} span is strictly above the cherry.
-- The edge leading to the cherry does not lie in the {2,3} span.
private def detached : Finpartition (insert 4 taxa) where
  parts := {{0, 1}, {2, 3}, {4}}
  supIndep := by
    apply Finset.supIndep_iff_pairwiseDisjoint.mpr
    change ∀ ⦃A⦄, A ∈ ({{0, 1}, {2, 3}, {4}} : Finset (Finset ℕ)) →
      ∀ ⦃B⦄, B ∈ ({{0, 1}, {2, 3}, {4}} : Finset (Finset ℕ)) → A ≠ B → Disjoint A B
    decide
  sup_parts := by decide
  bot_notMem := by decide

example : ¬ (inheritanceGraph star cherry detached).Adj
    ⟨{2, 3}, by decide⟩ ⟨{0, 1}, by decide⟩ := by
  simp only [inheritanceGraph]
  decide

example : IsAcyclicAgreementForest cherry crossing ⊥ := isAcyclicAgreementForest_bot _ _

end NonbinaryAgreementForestTest
