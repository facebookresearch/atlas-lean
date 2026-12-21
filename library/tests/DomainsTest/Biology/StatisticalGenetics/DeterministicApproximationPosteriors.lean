/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.DeterministicApproximationPosteriors
import Mathlib.Tactic.NormNum

open Finset StatisticalGenetics.DAP

-- The null model is the whole prior on an empty locus.
example : configurationPrior (fun _ : Fin 0 => 7) ∅ = 1 := by simp [configurationPrior]

-- With two equally likely additions the conditional screen ties, including at its boundary 1/2.
example (i : Fin 2) : conditionalScreen (fun _ => 1) ∅ i = 1 / 2 := by
  norm_num [conditionalScreen, Fin.sum_univ_two]

-- An SNP already in the conditioning model is not an eligible addition.
example : conditionalScreen (fun _ => 1) ({0} : Finset (Fin 2)) 0 = 0 := by simp [conditionalScreen]

-- A threshold above one does not remove any of the three singletons from the exhaustive start.
example : (exploredStratum (fun _ : Fin 3 => 0) (fun _ => 1) 2 1).card = 3 := by
  rw [exploredStratum_of_le_one _ _ _ le_rfl, card_powersetCard]
  decide

-- Starting with mass 6 at size 1, the two successive estimated masses are 6 and 2.
example : predictedMass 3 1 1 6 1 = 6 ∧ predictedMass 3 1 1 6 2 = 2 := by
  norm_num [predictedMass]

-- Empty locus: the adaptive correction has no tail beyond the null model.
example : (adaptiveSearch (fun _ : Fin 0 => 0) (fun _ => 1) 2 none).2 = 0 := by
  simp [adaptiveSearch]

open scoped NNReal

-- Null and pair have likelihood one, but both singleton extensions have zero likelihood.
private def pairedOnly (g : Finset (Fin 2)) : ℝ≥0 := if g.card = 1 then 0 else 1

example (i : Fin 2) : conditionalScreen pairedOnly ∅ i = 0 := by
  simp [conditionalScreen, pairedOnly]

-- Even at arbitrarily small positive log threshold, zero singleton evidence permits stopping
-- at size one. The pair, which still has strictly positive likelihood, is then not explored.
example (screen k : ℝ) (hk : 0 < k) : (univ : Finset (Fin 2)) ∉
    (adaptiveSearch (fun _ => 0) pairedOnly screen (some k)).1 := by
  let c := fun s => ∑ g ∈ exploredStratum (fun _ => 0) pairedOnly screen s,
    modelWeight (fun _ => 0) pairedOnly g
  have h₀ : c 0 = 1 / 4 := by
    norm_num [c, exploredStratum, candidates, powersetCard_zero, modelWeight, configurationPrior,
      pairedOnly, Fin.prod_univ_two]
  have h₁ : c 1 = 0 := by
    apply sum_eq_zero
    intro g hg
    rw [exploredStratum_of_le_one _ _ _ le_rfl] at hg
    have hsize := mem_powersetCard_univ.mp hg
    simp [modelWeight, pairedOnly, hsize]
  let ω := (∑ _i : Fin 2, Real.exp 0) / (2 : ℝ)
  have htest : c 1 ≤ ((2 - 1 + 1 : ℕ) : ℝ) * ω * c (1 - 1) ∧
      Real.logb 10 ((∑ j ∈ range (1 + 1), c j) / ∑ j ∈ range 1, c j) < k := by
    norm_num [ω, sum_range_succ, h₀, h₁, hk]
  have ht : stoppingSize 2 ω c (some k) ≤ 1 := by
    unfold stoppingSize
    dsimp only
    split
    · apply min'_le
      exact mem_filter.mpr ⟨by decide, htest⟩
    · next h => exact (h ⟨1, mem_filter.mpr ⟨by decide, htest⟩⟩).elim
  intro hmem
  have ht' : (univ : Finset (Fin 2)).card ≤ stoppingSize 2 ω c (some k) :=
    (mem_filter.mp hmem).2.1
  simp only [card_univ, Fintype.card_fin] at ht'
  omega
