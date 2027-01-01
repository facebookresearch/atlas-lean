/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescentMergeLaw

/-! # Checks for the clusters formed in a population of the multispecies coalescent -/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.MultispeciesCoalescentMergeLaw

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open Finset SpeciesTree

/-- The three clusters of two genes form a tree family. A family without the single genes does not,
nor does one with two sets that overlap. -/
example : IsTreeFamily ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) ∧
    ¬ IsTreeFamily ({{0, 1}} : Finset (Finset (Fin 2))) ∧
      ¬ IsTreeFamily ({{0}, {1}, {2}, {0, 1}, {1, 2}} : Finset (Finset (Fin 3))) :=
  ⟨⟨by decide, by decide, by decide⟩, fun h => absurd h.split (by decide),
    fun h => absurd h.nested (by decide)⟩

/-- A species that labels two leaves is excluded by `DistinctLeaves`. -/
example : (node (leaf 0) (leaf 1) 1 : SpeciesTree 2).DistinctLeaves ∧
    ¬ (node (leaf 0) (leaf 0) 1 : SpeciesTree 2).DistinctLeaves := by
  simp [DistinctLeaves, taxa]

private theorem distinct (i : Fin 2) : (leaf i).DistinctLeaves := trivial

private theorem disjoint : Disjoint (leaf 0 : SpeciesTree 2).taxa (leaf 1).taxa := by simp [taxa]

private theorem law_leaf (i : Fin 2) (A : Finset (Finset (Fin 2))) :
    clusterLaw (leaf i) A = if {{i}} = A then 1 else 0 := rfl

/-- Before any merger, two sister species have formed only the two single genes. -/
theorem law_before (A : Finset (Finset (Fin 2))) (hA : A = {{0}, {1}} ∨ A = {{0}, {1}, {0, 1}}) :
    mergeLaw (leaf 0 : SpeciesTree 2) (leaf 1) 0 A = if A = {{0}, {1}} then 1 else 0 := by
  rw [mergeLaw_zero (distinct 0) (distinct 1) disjoint, law_leaf, law_leaf]
  rcases hA with rfl | rfl
  · rw [ite_eq_left (by simp only [taxa]; decide), ite_eq_left (by simp only [taxa]; decide),
      ite_eq_left (by simp only [taxa]; decide), ite_eq_left rfl, mul_one]
  · rw [ite_eq_right (by simp only [taxa]; decide), ite_eq_right (by decide)]

/-- After one merger, two sister species have formed all three clusters. -/
theorem law_after : mergeLaw (leaf 0 : SpeciesTree 2) (leaf 1) 1 {{0}, {1}, {0, 1}} = 1 := by
  rw [mergeLaw_succ (distinct 0) (distinct 1) disjoint ⟨by decide, by decide, by decide⟩,
    show ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))).filter (fun c => 1 < #c) = {{0, 1}} by
      decide, sum_singleton,
    show ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))).erase {0, 1} = {{0}, {1}} by decide,
    law_before _ (.inl rfl)]
  have : 2 * #((leaf 0 : SpeciesTree 2).taxa ∪ (leaf 1 : SpeciesTree 2).taxa) -
      #({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) = 1 := by
    simp only [taxa]
    decide
  rw [this]
  simp

/-- A cluster of two genes without the single genes below it cannot arise. -/
example (s : ℕ) : mergeLaw (leaf 0 : SpeciesTree 2) (leaf 1) s {{0}, {0, 1}} = 0 :=
  mergeLaw_eq_zero (distinct 0) (distinct 1) disjoint s (c := {0, 1}) (by decide) (by decide)
    (by decide)

/-- The two genes have merged at the top of a branch of length `t` with probability
`1 - exp (-t)`. -/
example (t : ℝ) : clusterLaw (node (leaf 0) (leaf 1) t : SpeciesTree 2) {{0}, {1}, {0, 1}} =
    1 - Real.exp (-t) := by
  have : 2 * #((leaf 0 : SpeciesTree 2).taxa ∪ (leaf 1 : SpeciesTree 2).taxa) -
      #({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) = 1 := by
    simp only [taxa]
    decide
  rw [clusterLaw_node (distinct 0) (distinct 1) disjoint, this]
  simp only [sum_range_succ, sum_range_zero, law_after, law_before _ (.inr rfl)]
  rw [ite_eq_right (by decide), tavareProb_two_one]
  ring

/-- The only gene tree of two genes has probability `1`, whatever the root branch length. -/
example (t : ℝ) :
    geneTreeProb (node (leaf 0) (leaf 1) t : SpeciesTree 2) (· = {{0}, {1}, {0, 1}}) = 1 := by
  rw [geneTreeProb_node (distinct 0) (distinct 1) disjoint t (by simp only [taxa]; decide)]
  simp only [sum_range_succ, sum_range_zero, law_after, law_before _ (.inr rfl)]
  rw [ite_eq_right (by decide)]
  ring

end DomainsTest.Biology.PopulationGenetics.MultispeciesCoalescentMergeLaw
