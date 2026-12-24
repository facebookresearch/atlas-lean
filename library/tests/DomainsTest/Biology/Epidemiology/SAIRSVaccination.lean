/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SAIRSVaccination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Numerical and boundary checks for the vaccinated SAIRS model -/

@[expose] public section

namespace SAIRSVaccination.Test

private noncomputable def vaccinated : Rates :=
  ⟨6, 3, 1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

example : reproductionNumber vaccinated = 5 / 3 ∧ diseaseFree vaccinated 0 = 2 / 3 ∧
    diseaseFree vaccinated 3 = 1 / 3 := by
  norm_num [reproductionNumber, diseaseFree, vaccinated]

-- At this DFE the matrices act on the infected coordinates in the order (A,I).
example : newInfectionMatrix vaccinated = !![4, 2; 0, 0] ∧
    transferMatrix vaccinated = !![3, 0; -1, 2] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [newInfectionMatrix, transferMatrix, diseaseFree, vaccinated]

example : endemic vaccinated = ![2 / 5, 8 / 45, 4 / 45, 1 / 3] := by
  funext j
  fin_cases j <;> norm_num [endemic, vaccinated]

example : field vaccinated ![2 / 5, 8 / 45, 4 / 45, 1 / 3] = 0 := by
  funext j
  fin_cases j <;> norm_num [field, vaccinated]

-- A nonstationary point distinguishes the two transmission and recovery flows.
private noncomputable def distinctRates : Rates :=
  ⟨6, 3, 1, 2, 3, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

example : field distinctRates ![1 / 2, 1 / 4, 1 / 8, 1 / 8] =
    ![-13 / 16, -1 / 16, -1 / 4, 9 / 8] := by
  funext j
  fin_cases j <;> norm_num [field, distinctRates]

-- With no vaccination or waning, choose equal rates to land exactly on the threshold.
private noncomputable def critical : Rates :=
  ⟨2, 2, 1, 1, 1, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, le_rfl, le_rfl⟩

example : reproductionNumber critical = 1 ∧ endemic critical = diseaseFree critical ∧
    endemic critical ∉ positiveSimplex := by
  have h : reproductionNumber critical = 1 := by norm_num [reproductionNumber, critical, vaccinated]
  refine ⟨h, ?_, ?_⟩
  · funext j
    fin_cases j <;> norm_num [endemic, diseaseFree, critical, vaccinated]
  · rw [endemic_mem_iff, h]
    exact lt_irrefl _

end SAIRSVaccination.Test
