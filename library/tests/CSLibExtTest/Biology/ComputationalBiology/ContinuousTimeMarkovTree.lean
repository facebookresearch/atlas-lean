/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Biology.ComputationalBiology.ContinuousTimeMarkovTree
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel
import Mathlib.Tactic.NormNum

/-!
# Tests for continuous-time site-pattern laws
-/

open Cslib.Bioinformatics.Phylogenetics ProbabilityTheory
open WantedExt.Biology.ComputationalBiology.GeneralMarkovFlatteningWanted

-- The two-taxon tree admits length zero on its only edge even in the open model.
example : leafDist (⊤ : SimpleGraph (Fin 2)) id 0 (fun _ : Fin 2 => (1 / 2 : ℝ))
    (fun _ _ => 1) ∈ continuousTimeLeafModel 2 ⊤ id true := by
  let π : Fin 2 → ℝ := fun _ => 1 / 2
  have hπ : ∀ i, 0 < π i := by intro i; norm_num [π]
  have hsum : ∑ i, π i = 1 := by norm_num [π, Fin.sum_univ_two]
  refine ⟨0, π, fun _ _ => equalInputRate π 1, fun _ _ => 0, hπ, hsum, ?_, ?_⟩
  · intro a b _
    refine ⟨isRateMatrix_equalInputRate (fun i => (hπ i).le) hsum zero_le_one,
      ?_, le_rfl, fun _ ha => (ha ⟨a, rfl⟩).elim⟩
    intro i j
    by_cases h : i = j
    · subst j
      exact .refl
    · exact .single ⟨h, by simpa [equalInputRate, h] using hπ j⟩
  · simp [π]

-- Dropping the internal-length constraint keeps every four-state law.
example {X V : Type} [Fintype V] (G : SimpleGraph V) (label : X → V) :
    continuousTimeLeafModel 4 G label true ⊆ continuousTimeLeafModel 4 G label false := by
  rintro p ⟨r, π, Q, t, hπ, hsum, he, hp⟩
  refine ⟨r, π, Q, t, hπ, hsum, ?_, hp⟩
  intro a b hab
  obtain ⟨hQ, hirr, ht, _⟩ := he a b hab
  exact ⟨hQ, hirr, ht, by simp⟩
