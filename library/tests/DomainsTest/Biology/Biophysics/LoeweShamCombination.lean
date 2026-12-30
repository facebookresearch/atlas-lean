/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoeweShamCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for Loewe additivity in a sham combination

`DomainsTest.Biology.Biophysics.LoeweShamCombination.unequal_doses` checks the
response formulas, interior effect, index and uniqueness for unequal positive
concentrations with Hill exponent two away from half-saturation.
`DomainsTest.Biology.Biophysics.LoeweShamCombination.zero_first_dose` and
`DomainsTest.Biology.Biophysics.LoeweShamCombination.zero_second_dose` check the
index and uniqueness when either concentration is zero and the other is positive.
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.LoeweShamCombination

open MathlibExt.Biology.Biophysics.Pharmacodynamics
open Domains.Biology.Biophysics.CombinationIndex
open Domains.Biology.Biophysics.LoeweShamCombination

/-- `DomainsTest.Biology.Biophysics.LoeweShamCombination.unequal_doses` checks all
five clauses with baseline one, upper effect nine, half-saturation two, exponent
two, and doses one and two. -/
public theorem unequal_doses :
    response 1 8 2 2 3 = 85 / 13 ∧
    (∀ C : ℝ, 0 ≤ C →
      response 1 8 2 2 C = 1 + 8 * ((C / 2) ^ (2 : ℝ) / (1 + (C / 2) ^ (2 : ℝ)))) ∧
    (∀ y ∈ Set.Ioo (1 : ℝ) 9,
      inverseConcentration 1 8 2 2 y = 2 * ((y - 1) / (9 - y)) ^ (1 / (2 : ℝ))) ∧
    (85 / 13 : ℝ) ∈ Set.Ioo 1 9 ∧
    combinationIndex (fun _ => inverseConcentration 1 8 2 2) ![1, 2] (85 / 13) = 1 ∧
    (∀ y ∈ Set.Ioo (1 : ℝ) 9,
      combinationIndex (fun _ => inverseConcentration 1 8 2 2) ![1, 2] y = 1 ↔
        y = 85 / 13) := by
  have h := loeweAdditivity_shamCombination 1 9 2 2 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only at h
  have hValue : response 1 8 2 2 3 = 85 / 13 := by
    have hFormula := h.1 3 (by norm_num)
    norm_num [Real.rpow_natCast] at hFormula
    exact hFormula
  rw [hValue] at h
  exact ⟨hValue, h⟩

/-- `DomainsTest.Biology.Biophysics.LoeweShamCombination.zero_first_dose` checks
an allowed zero first dose and positive second dose with exponent two. -/
public theorem zero_first_dose :
    combinationIndex (fun _ => inverseConcentration 1 8 2 2) ![0, 3] (85 / 13) = 1 ∧
    (∀ y ∈ Set.Ioo (1 : ℝ) 9,
      combinationIndex (fun _ => inverseConcentration 1 8 2 2) ![0, 3] y = 1 ↔
        y = 85 / 13) := by
  have h := loeweAdditivity_shamCombination 1 9 2 2 0 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only at h
  rw [unequal_doses.1] at h
  exact h.2.2.2

/-- `DomainsTest.Biology.Biophysics.LoeweShamCombination.zero_second_dose` checks
an allowed zero second dose and positive first dose with exponent two. -/
public theorem zero_second_dose :
    combinationIndex (fun _ => inverseConcentration 1 8 2 2) ![3, 0] (85 / 13) = 1 ∧
    (∀ y ∈ Set.Ioo (1 : ℝ) 9,
      combinationIndex (fun _ => inverseConcentration 1 8 2 2) ![3, 0] y = 1 ↔
        y = 85 / 13) := by
  have h := loeweAdditivity_shamCombination 1 9 2 2 3 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only at h
  rw [unequal_doses.1] at h
  exact h.2.2.2

end DomainsTest.Biology.Biophysics.LoeweShamCombination
