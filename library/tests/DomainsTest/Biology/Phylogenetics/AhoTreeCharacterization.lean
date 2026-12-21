/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.AhoTreeCharacterization
import Mathlib.Tactic.FinCases

/-!
# Tests for the Aho characterization of best match graphs

These tests use
`WantedExt.Biology.AhoTreeCharacterizationWanted.isBestMatchGraph_iff_ahoTree_explains`
to recover a multifurcating star, to build a tree for two disjoint best match components,
and to exclude an edgeless graph with two used colours.

## Main results

* `DomainsTest.Biology.Phylogenetics.AhoTreeCharacterization.star_builds`
* `DomainsTest.Biology.Phylogenetics.AhoTreeCharacterization.emptyGraph_rejected`
* `DomainsTest.Biology.Phylogenetics.AhoTreeCharacterization.disconnected_builds`
* `DomainsTest.Biology.Phylogenetics.AhoTreeCharacterization.leastResolved_unique`

Source: D. Schaller et al., "Corrigendum to 'Best match graphs'", Journal of Mathematical
Biology 82 (2021), 47, Definition 1, Corollary 1, Theorem 1 and corrected Algorithm 1,
https://doi.org/10.1007/s00285-021-01601-6. See also M. Geiß et al., "Best match graphs",
Journal of Mathematical Biology 78 (2019), 2015–2057,
https://doi.org/10.1007/s00285-019-01332-9.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.AhoTreeCharacterization

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted

private def colour (x : Fin 3) : Fin 2 := if x = 0 then 0 else 1

private def star : Finset (Finset (Fin 3)) :=
  insert Finset.univ (Finset.univ.image fun x => {x})

private def completeGraph : Digraph (Fin 3) where
  Adj x y := colour x ≠ colour y

private theorem colour_surjective : Function.Surjective colour := by
  intro c
  fin_cases c
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

private theorem star_hierarchy : IsHierarchy Finset.univ star := by
  classical
  simpa [star] using isHierarchy_completion (S := (Finset.univ : Finset (Fin 3)))
    (F := ∅) (by simp) (by simp) (by simp)

private theorem star_lca (x y : Fin 3) (hne : x ≠ y) : lcaCluster star x y = Finset.univ := by
  classical
  ext z
  simp only [lcaCluster, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro C hC hx hy
  simp only [star, Finset.mem_insert, Finset.mem_image] at hC
  rcases hC with rfl | ⟨w, _, rfl⟩
  · exact Finset.mem_univ _
  · exact False.elim (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))

private theorem star_explains : Explains star completeGraph colour := by
  classical
  refine ⟨star_hierarchy, ?_⟩
  apply Digraph.ext
  funext x y
  apply propext
  change (colour x ≠ colour y ∧
    ∀ y', colour y' = colour y → lcaCluster star x y ⊆ lcaCluster star x y') ↔
      colour x ≠ colour y
  constructor
  · exact And.left
  · intro hcol
    refine ⟨hcol, ?_⟩
    intro y' hy'
    have hxy : x ≠ y := fun heq => hcol (congrArg colour heq)
    have hxy' : x ≠ y' := fun heq => hcol ((congrArg colour heq).trans hy')
    rw [star_lca x y hxy, star_lca x y' hxy']

private theorem star_leastResolved : LeastResolved star completeGraph colour := by
  classical
  refine ⟨star_explains, ?_⟩
  intro C hC hcard hroot
  simp only [star, Finset.mem_insert, Finset.mem_image] at hC
  rcases hC with rfl | ⟨x, _, rfl⟩
  · exact False.elim (hroot rfl)
  · simp only [Finset.card_singleton] at hcard
    omega

/-- `DomainsTest.Biology.Phylogenetics.AhoTreeCharacterization.star_builds` identifies the
three-leaf multifurcating Aho tree and its unique least resolved explaining hierarchy. -/
private theorem star_builds : ahoTree (informativeTriples completeGraph colour) = some star ∧
    ∀ H : Finset (Finset (Fin 3)), LeastResolved H completeGraph colour → H = star := by
  obtain ⟨H, hbuild, _, huniq⟩ :=
    (isBestMatchGraph_iff_ahoTree_explains (Fin 3) 2 completeGraph colour colour_surjective).2
      ⟨star, star_explains⟩
  have heq := huniq star star_leastResolved
  subst H
  exact ⟨hbuild, huniq⟩

private def emptyGraph : Digraph (Fin 3) where
  Adj _ _ := False

private theorem emptyGraph_not_bestMatch : ¬ IsBestMatchGraph emptyGraph colour := by
  rintro ⟨H, hH⟩
  have only_red : ∀ y : Fin 3, colour y = colour 0 → y = 0 := by
    intro y
    fin_cases y <;> decide
  have hArc : (bestMatchGraph H colour).Adj 1 0 := by
    refine ⟨by decide, ?_⟩
    intro y hy
    rw [only_red y hy]
  rw [hH.2] at hArc
  exact hArc

/-- `DomainsTest.Biology.Phylogenetics.AhoTreeCharacterization.emptyGraph_rejected` exercises
the reverse implication on an edgeless graph with two used colours. -/
private theorem emptyGraph_rejected : ¬ ∃ H : Finset (Finset (Fin 3)),
    ahoTree (informativeTriples emptyGraph colour) = some H ∧ Explains H emptyGraph colour := by
  intro h
  exact emptyGraph_not_bestMatch
    ((isBestMatchGraph_iff_ahoTree_explains (Fin 3) 2 emptyGraph colour colour_surjective).1.mpr h)

private def pairedColour (x : Fin 4) : Fin 2 := if x = 0 ∨ x = 2 then 0 else 1

private def pairedGraph : Digraph (Fin 4) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)

private def pairedHierarchy : Finset (Finset (Fin 4)) :=
  {Finset.univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}

private theorem pairedColour_surjective : Function.Surjective pairedColour := by
  intro c
  fin_cases c
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

private theorem pairedHierarchy_explains : Explains pairedHierarchy pairedGraph pairedColour := by
  refine ⟨?_, ?_⟩
  · simp [IsHierarchy, pairedHierarchy, Finset.subset_iff,
      Finset.disjoint_left, Fin.forall_fin_succ]
  apply Digraph.ext
  funext x y
  apply propext
  change (pairedColour x ≠ pairedColour y ∧
    ∀ y', pairedColour y' = pairedColour y →
      lcaCluster pairedHierarchy x y ⊆ lcaCluster pairedHierarchy x y') ↔ pairedGraph.Adj x y
  fin_cases x <;> fin_cases y <;>
    simp [pairedColour, pairedGraph, lcaCluster, pairedHierarchy,
      Finset.subset_iff, Fin.forall_fin_succ]

/-- `DomainsTest.Biology.Phylogenetics.AhoTreeCharacterization.disconnected_builds` applies the
characterization to two disjoint, nontrivial best match components. -/
private theorem disconnected_builds : ∃ H : Finset (Finset (Fin 4)),
    ahoTree (informativeTriples pairedGraph pairedColour) = some H ∧
      Explains H pairedGraph pairedColour := by
  exact (isBestMatchGraph_iff_ahoTree_explains
    (Fin 4) 2 pairedGraph pairedColour pairedColour_surjective).1.mp
      ⟨pairedHierarchy, pairedHierarchy_explains⟩

/-- `DomainsTest.Biology.Phylogenetics.AhoTreeCharacterization.leastResolved_unique` compares
any two least resolved explaining hierarchies directly as cluster systems. -/
public theorem leastResolved_unique
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (n : ℕ) (G : Digraph α) (σ : α → Fin n) (hσ : Function.Surjective σ)
    (H H' : Finset (Finset α))
    (hH : LeastResolved H G σ) (hH' : LeastResolved H' G σ) : H = H' := by
  obtain ⟨_, _, _, huniq⟩ :=
    (isBestMatchGraph_iff_ahoTree_explains α n G σ hσ).2 ⟨H, hH.1⟩
  exact (huniq H hH).trans (huniq H' hH').symm

end DomainsTest.Biology.Phylogenetics.AhoTreeCharacterization
