/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeRankedProbabilityRoot

/-!
# Ranked probability at the root boundary, on concrete trees

Instantiates the root-boundary sum on a dated three-leaf species tree with two ranked gene
histories (cutoffs two and three) and on a two-leaf tree (cutoff two, no finite epoch).
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTreeRankedProbabilityRoot

open Domains.Biology.PopulationGenetics.RankedGeneTree
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Finset

/-- Species history on three leaves: merge `{0, 1}`, then the rest. -/
def speciesHist3 : RankedHistory 3 := fun i => match i with
  | ⟨0, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 3)
  | ⟨1, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 2)
  | ⟨n + 2, hi⟩ => absurd hi (by omega)

/-- Gene history agreeing with the species merger order. -/
def geneAgree3 : RankedHistory 3 := fun i => match i with
  | ⟨0, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 3)
  | ⟨1, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 2)
  | ⟨n + 2, hi⟩ => absurd hi (by omega)

/-- Gene history whose first merger crosses the species populations. -/
def geneCross3 : RankedHistory 3 := fun i => match i with
  | ⟨0, _⟩ => (⟨{0, 2}, by decide⟩ : LineagePair 3)
  | ⟨1, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 2)
  | ⟨n + 2, hi⟩ => absurd hi (by omega)

/-- The only ranked history on two leaves: merge `{0, 1}` at once. -/
def hist2 : RankedHistory 2 := fun i => match i with
  | ⟨0, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 2)
  | ⟨n + 1, hi⟩ => absurd hi (by omega)

/-- Dated species tree on three leaves with divergence ages `1, 2`. -/
def tree3 : DatedTree 3 :=
  ⟨speciesHist3, fun i => ((i.val + 1 : ℕ) : ℝ), by
    intro a b hab
    dsimp only
    exact Nat.cast_lt.mpr (by have hval : a.val < b.val := Fin.lt_def.mp hab; omega),
    by
    intro i
    exact Nat.cast_nonneg _⟩

/-- Dated species tree on two leaves with divergence age `1`. -/
def tree2 : DatedTree 2 :=
  ⟨hist2, fun i => ((i.val + 1 : ℕ) : ℝ), by
    intro a b hab
    have hval : a.val < b.val := Fin.lt_def.mp hab
    have ha0 := a.isLt
    have hb0 := b.isLt
    exact absurd hval (by omega),
    by
    intro i
    exact Nat.cast_nonneg _⟩

/-- The agreeing history keeps two lineages at the root boundary. -/
theorem cutoff_agree : minimumLineages tree3 geneAgree3 (3 - 2) = 2 := by decide

/-- The crossing history keeps three lineages at the root boundary. -/
theorem cutoff_cross : minimumLineages tree3 geneCross3 (3 - 2) = 3 := by decide

/-- With no finite epoch, both lineages survive to the root boundary. -/
theorem cutoff_two : minimumLineages tree2 hist2 (2 - 2) = 2 := by decide

/-- Ranked probability on the agreeing history sums two boundary terms. -/
theorem prob_agree : rankedProbability tree3 geneAgree3
    = ∑ ℓ ∈ Icc 2 3, boundaryMass tree3 geneAgree3 1 ℓ
      / (Fintype.card (RankedHistory ℓ) : ℝ) := by
  have h := rankedProbability_root tree3 geneAgree3 (by decide)
  have hcut : minimumLineages tree3 geneAgree3 (3 - 2) = 2 := by decide
  have h32 : (3 : ℕ) - 2 = 1 := rfl
  rw [hcut, h32] at h
  exact h

/-- Ranked probability on the crossing history sums one boundary term. -/
theorem prob_cross : rankedProbability tree3 geneCross3
    = ∑ ℓ ∈ Icc 3 3, boundaryMass tree3 geneCross3 1 ℓ
      / (Fintype.card (RankedHistory ℓ) : ℝ) := by
  have h := rankedProbability_root tree3 geneCross3 (by decide)
  have hcut : minimumLineages tree3 geneCross3 (3 - 2) = 3 := by decide
  have h32 : (3 : ℕ) - 2 = 1 := rfl
  rw [hcut, h32] at h
  exact h

/-- Ranked probability on two leaves sums the single surviving count. -/
theorem prob_two : rankedProbability tree2 hist2
    = ∑ ℓ ∈ Icc 2 2, boundaryMass tree2 hist2 0 ℓ
      / (Fintype.card (RankedHistory ℓ) : ℝ) := by
  have h := rankedProbability_root tree2 hist2 (by decide)
  have hcut : minimumLineages tree2 hist2 (2 - 2) = 2 := by decide
  have h22 : (2 : ℕ) - 2 = 0 := rfl
  rw [hcut, h22] at h
  exact h

end DomainsTest.Biology.PopulationGenetics.RankedGeneTreeRankedProbabilityRoot
