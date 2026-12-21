/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HouseholdReproductionNumber
import Mathlib.Tactic.NormNum

/-! # Regression tests for the household characteristic root -/

open Domains.Biology.Epidemiology.HouseholdReproductionNumber
open WantedExt.Biology.Epidemiology.HouseholdReproductionNumberWanted

private def μ : Fin 1 → ℝ := fun _ ↦ 1

-- Directly solve the scalar equation 2 / λ = 1 without the household theorem.
example : ∃! lam : ℝ, 0 < lam ∧ ∑ i, 2 * μ i / lam ^ ((i : ℕ) + 1) = 1 := by
  refine ⟨2, ⟨by norm_num, by norm_num [Fin.sum_univ_one, μ]⟩, ?_⟩
  intro lam hlam
  have he : 2 / lam = 1 := by simpa [Fin.sum_univ_one, μ] using hlam.2
  simpa using ((div_eq_iff hlam.1.ne').mp he).symm

-- The one-by-one matrix is the scalar 2, whose complex spectrum is {2}.
private theorem spectralFixture : spectralRadiusReal (householdMatrix 2 μ) = 2 := by
  have hA : (householdMatrix 2 μ).map (algebraMap ℝ ℂ) =
      algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) 2 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.map_apply, householdMatrix_apply,
      Algebra.algebraMap_eq_smul_one (2 : ℂ)]
    norm_num [μ, Matrix.one_apply, Matrix.smul_apply]
  rw [spectralRadiusReal_eq_toReal, hA, spectralRadius_eq_of_unital, spectrum.scalar_eq]
  simp [← ENNReal.ofReal_coe_nnreal]

example : (∃! lam : ℝ, 0 < lam ∧ ∑ i, 2 * μ i / lam ^ ((i : ℕ) + 1) = 1) ∧
    ∀ lam : ℝ, 0 < lam → ∑ i, 2 * μ i / lam ^ ((i : ℕ) + 1) = 1 → lam = 2 := by
  simpa only [spectralFixture] using
    existsUnique_root_eq_spectralRadius (by decide : 0 < 1) 2 μ (by norm_num) rfl
      (fun _ ↦ by norm_num [μ])
