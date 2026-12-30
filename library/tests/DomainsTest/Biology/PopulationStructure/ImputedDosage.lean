/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationStructure.ImputedDosage
import Mathlib.Tactic.NormNum

/-!
# Tests for the imputed dosage
-/

namespace DomainsTest.Biology.PopulationStructure.ImputedDosage

open MathlibExt.Probability.FiniteProbability
open Domains.Biology.PopulationStructure.ImputedDosage

-- Genotype probabilities `1/4, 1/2, 1/4` give dosage `1`.
example : expectation ![1 / 4, 1 / 2, 1 / 4] (fun g : Fin 3 => ((g : ℕ) : ℝ)) = 1 := by
  rw [(imputedDosage_eq_and_mem_Icc ![1 / 4, 1 / 2, 1 / 4]
    (fun g => by fin_cases g <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)).1]
  norm_num

-- A certain homozygote for the specified allele gives the largest dosage, `2`.
example : expectation ![0, 0, 1] (fun g : Fin 3 => ((g : ℕ) : ℝ)) = 2 := by
  rw [(imputedDosage_eq_and_mem_Icc ![0, 0, 1]
    (fun g => by fin_cases g <;> norm_num) (by simp [Fin.sum_univ_three])).1]
  norm_num

-- Any genotype probabilities give a dosage in `[0, 2]`.
example (p : Fin 3 → ℝ) (hp0 : ∀ g, 0 ≤ p g) (hp : ∑ g, p g = 1) :
    0 ≤ p 1 + 2 * p 2 ∧ p 1 + 2 * p 2 ≤ 2 := by
  obtain ⟨h, h0, h2⟩ := imputedDosage_eq_and_mem_Icc p hp0 hp
  exact ⟨h ▸ h0, h ▸ h2⟩

end DomainsTest.Biology.PopulationStructure.ImputedDosage
