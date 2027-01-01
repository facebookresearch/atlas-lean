/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.SEIREducation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests of the SEIR model with education

With two different saturation coefficients, halving infectiousness after education puts
this example above threshold. Eliminating transmission after education puts it at equality.
-/

namespace DomainsTest.Biology.Epidemiology.SEIREducation

open Domains.Biology.Epidemiology.SEIREducation
open Domains.Biology.Epidemiology.SEIREducation.Parameters

private noncomputable def rates : Parameters where
  Λ := 8
  μ := 1
  κ := 1
  σ := 1
  γ₁ := 1
  γ₂ := 1
  δ₁ := 1
  δ₂ := 1
  β := 1
  α₁ := 1
  α₂ := 2
  η := 1 / 2
  recruitment_pos := by norm_num
  mortality_pos := by norm_num
  progression_nonneg := by norm_num
  education_nonneg := by norm_num
  recovery_nonneg := by norm_num
  diseaseMortality_nonneg := by norm_num
  transmission_nonneg := by norm_num
  saturation_nonneg := by norm_num
  relative_mem := by norm_num [Set.mem_Ico]

example : rates.vectorField ![2, 1, 1, 1, 1] = ![14 / 3, -2 / 3, -3, -2, 1] := by
  funext i
  fin_cases i <;> norm_num [vectorField, forceOfInfection, rates, exposedExitRate,
    uneducatedExitRate, educatedExitRate]

example : rates.vectorField ![8, 0, 0, 0, 0] = 0 := by
  simpa [diseaseFreeState, rates] using rates.diseaseFree_equilibrium.2.1

example : rates.InteriorRates := by
  norm_num [InteriorRates, rates]

example : ¬ ({ rates with σ := 0, education_nonneg := le_rfl } : Parameters).InteriorRates := by
  simp [InteriorRates]

example : rates.reproductionNumber = 7 / 6 := by
  rw [reproductionNumber_eq]
  norm_num [rates, exposedExitRate, uneducatedExitRate, educatedExitRate]

private noncomputable def reduced : Parameters :=
  { rates with η := 0, relative_mem := by norm_num [Set.mem_Ico] }

example : reduced.reproductionNumber = 1 := by
  rw [reproductionNumber_eq_of_noTransmission _ rfl]
  norm_num [reduced, rates, exposedExitRate, uneducatedExitRate]

end DomainsTest.Biology.Epidemiology.SEIREducation
