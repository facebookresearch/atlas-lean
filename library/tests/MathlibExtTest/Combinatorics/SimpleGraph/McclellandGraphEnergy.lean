/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.McclellandGraphEnergy
import Mathlib.Tactic.NormNum

open SimpleGraph

-- Degenerate empty graph on `Fin 0`: both bounds equal 0.
example : (⊥ : SimpleGraph (Fin 0)).energy = 0 := by
  have h := (⊥ : SimpleGraph (Fin 0)).mcclelland_energy_bounds
  have hu : (⊥ : SimpleGraph (Fin 0)).energy ≤ 0 := by simpa using h.2.1
  have hl : 0 ≤ (⊥ : SimpleGraph (Fin 0)).energy := (Real.sqrt_nonneg _).trans h.1
  linarith

-- Single vertex graph `K₁` (`n = 1, m = 0`): upper and lower equality both hold.
example :
    (⊥ : SimpleGraph (Fin 1)).energy = 0 ∧
    Real.sqrt (2 * ((⊥ : SimpleGraph (Fin 1)).edgeFinset.card : ℝ) +
      (Fintype.card (Fin 1) : ℝ) * ((Fintype.card (Fin 1) : ℝ) - 1) *
        |((⊥ : SimpleGraph (Fin 1)).adjMatrix ℝ).det| ^
          ((2 : ℝ) / (Fintype.card (Fin 1) : ℝ))) =
      (⊥ : SimpleGraph (Fin 1)).energy := by
  have h := (⊥ : SimpleGraph (Fin 1)).mcclelland_energy_bounds
  refine ⟨?_, ?_⟩
  · have hu := h.2.2.1.mpr (Or.inl (by simp))
    have hc : ∀ inst : Fintype (⊥ : SimpleGraph (Fin 1)).edgeSet,
        (@SimpleGraph.edgeFinset (Fin 1) ⊥ inst).card = 0 := fun _ => by simp
    simpa [hc] using hu
  · convert h.2.2.2.mpr (Or.inl (by simp))

-- Complete graph `K₂` (`n = 2, m = 1`): 1-regular, both bounds equal `2`.
example : (⊤ : SimpleGraph (Fin 2)).energy = 2 := by
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    intro v; fin_cases v <;> decide
  have hm : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have heq := (⊤ : SimpleGraph (Fin 2)).mcclelland_energy_bounds.2.2.1.mpr (Or.inr hreg)
  rw [hm] at heq
  rw [heq, show (2 * (1 : ℕ) * (Fintype.card (Fin 2) : ℝ)) = (2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

-- Complete graph `K₃` (`n = 3, m = 3`): strict inequality in both upper and lower bounds!
example :
    Real.sqrt (2 * ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) +
      (Fintype.card (Fin 3) : ℝ) * ((Fintype.card (Fin 3) : ℝ) - 1) *
        |((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).det| ^
          ((2 : ℝ) / (Fintype.card (Fin 3) : ℝ))) <
      (⊤ : SimpleGraph (Fin 3)).energy ∧
    (⊤ : SimpleGraph (Fin 3)).energy <
      Real.sqrt (2 * ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) *
        (Fintype.card (Fin 3) : ℝ)) := by
  have h := (⊤ : SimpleGraph (Fin 3)).mcclelland_energy_bounds
  have hm : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card ≠ 0 := by decide
  have hnr : ¬ (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 1 := by
    intro hreg
    have := hreg 0
    have hdeg : (⊤ : SimpleGraph (Fin 3)).degree 0 = 2 := by decide
    omega
  constructor
  · refine lt_of_le_of_ne h.1 ?_
    intro heq
    rcases h.2.2.2.mp heq with hn | hm0 | hreg
    · norm_num at hn
    · exact hm hm0
    · exact hnr hreg
  · refine lt_of_le_of_ne h.2.1 ?_
    intro heq
    rcases h.2.2.1.mp heq with hm0 | hreg
    · exact hm hm0
    · exact hnr hreg

-- Empty graph on `Fin 3` (`n = 3, m = 0`): equality holds in both bounds even for `n > 2`.
example : (⊥ : SimpleGraph (Fin 3)).energy = 0 := by
  have h := (⊥ : SimpleGraph (Fin 3)).mcclelland_energy_bounds
  have hu := h.2.2.1.mpr (Or.inl (by simp))
  have hc : ∀ inst : Fintype (⊥ : SimpleGraph (Fin 3)).edgeSet,
      (@SimpleGraph.edgeFinset (Fin 3) ⊥ inst).card = 0 := fun _ => by simp
  simpa [hc] using hu

-- Disjoint union of two edges (`n = 4, m = 2`, 1-regular): both bounds tight, energy equals 4.
example :
    let M : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j =>
      (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)
    M.energy = 4 := by
  intro M
  have hreg : M.IsRegularOfDegree 1 := by intro v; fin_cases v <;> decide
  have hm : M.edgeFinset.card = 2 := by decide
  have heq := M.mcclelland_energy_bounds.2.2.1.mpr (Or.inr hreg)
  rw [hm] at heq
  rw [heq, show (2 * (2 : ℕ) * (Fintype.card (Fin 4) : ℝ)) = (4 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
