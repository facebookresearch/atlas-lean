/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Epidemiology.SEIAHRLockdown
import Mathlib.Tactic.NormNum

/-! # Checks for the SEIAHR routes and nonmixing lockdown class -/

open Domains.Biology.Epidemiology.SEIAHRLockdown
open Domains.Biology.Epidemiology.SEIAHRLockdown.SEIAHRParameters

namespace DomainsTest.Biology.Epidemiology.SEIAHRLockdown

private noncomputable def rates : SEIAHRParameters where
  Λ := 6
  μ := 1
  β₁ := 4
  β₂ := 8
  ρ := 1 / 2
  σ := 1
  κ := 1 / 2
  τ := 1
  γ₁ := 0
  γ₂ := 0
  γ₃ := 0
  δ := 0
  recruit_pos := by norm_num
  death_pos := by norm_num
  community_nonneg := by norm_num
  hospital_nonneg := by norm_num
  contact := by norm_num [Set.mem_Icc]
  progress_nonneg := by norm_num
  symptomatic := by norm_num [Set.mem_Icc]
  admission_nonneg := by norm_num
  recovery₁ := le_rfl
  recovery₂ := le_rfl
  recovery₃ := le_rfl
  mortality_nonneg := le_rfl

example : rates.communityContribution = 3 / 2 ∧ rates.hospitalContribution = 1 / 2 := by
  norm_num [communityContribution, hospitalContribution, rates]

example : (rates.lockdownDFE 2 1).2 = 3 ∧
    rates.reproductionNumber (rates.lockdownDFE 2 1).1 = 2 := by
  obtain ⟨-, -, h, h'⟩ := rates.diseaseFree_comparison (ℓ := 2) (ω := 1) (by norm_num) zero_le_one
  rw [h', h]
  norm_num [lockdownDFE, communityContribution, hospitalContribution, rates]

-- Three more individuals in lockdown do not dilute the mixing incidence.
example : (rates.lockdownField 2 1 (![1, 0, 1, 0, 1, 0], 3)).1 1 = 8 / 3 := by
  norm_num [lockdownField, seiahrField, Fin.sum_univ_succ, rates]

example : rates.seiahrField 0 = ![6, 0, 0, 0, 0, 0] := by
  norm_num [seiahrField, rates]

end DomainsTest.Biology.Epidemiology.SEIAHRLockdown
