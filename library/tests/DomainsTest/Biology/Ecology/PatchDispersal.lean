/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PatchDispersal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for dispersal and growth on one and two patches
-/

open Matrix ProbabilityTheory Domains.Biology.Ecology.NoisyPatchSelection
  Domains.Biology.Ecology.PatchDispersal

namespace DomainsTest.Biology.Ecology.PatchDispersal

private noncomputable def rates : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 2; 1, -1]

-- Asymmetric rates distinguish the incoming flux from multiplication by the original matrix.
example : (ratesᵀ *ᵥ ![3, 1]) 0 = -5 ∧ ∑ i, (ratesᵀ *ᵥ ![3, 1]) i = 0 := by
  have hD : IsRateMatrix rates := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [rates] at *
    · intro i
      fin_cases i <;> norm_num [rates, Fin.sum_univ_two]
  exact ⟨by norm_num [rates, mulVec, dotProduct, Fin.sum_univ_two], sum_dispersalFlux hD _⟩

example (j : Fin 2) : ∑ i, patchFluctuation ![(1 : ℝ) / 4, 3 / 4] i j = 0 :=
  sum_patchFluctuation (by norm_num [Fin.sum_univ_two]) j

-- At a vertex even the individual fluctuation coefficients vanish.
example : patchFluctuation ![(1 : ℝ), 0] = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [patchFluctuation, diagonal_apply, vecMulVec]

example : (NoisyPatchModel.mk ![2] ![7] !![6]).stochasticGrowthRate ![1] = -1 := by
  rw [stochasticGrowthRate_single_patch (0 : Fin 1) _ (by simp)]
  norm_num

end DomainsTest.Biology.Ecology.PatchDispersal
