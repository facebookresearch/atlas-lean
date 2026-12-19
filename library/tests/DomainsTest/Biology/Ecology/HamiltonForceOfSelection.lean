/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HamiltonForceOfSelection
import Mathlib.Tactic.NormNum

/-! # Regression tests for Hamilton's survival indicator -/

namespace DomainsTest.Biology.Ecology.HamiltonForceOfSelection

open Finset
open Domains.Biology.Ecology.HamiltonFecunditySensitivity
open Domains.Biology.Ecology.HamiltonForceOfSelection

private def p (_ : ℕ) : ℝ := 1
private def m (x : ℕ) : ℝ := if x = 2 then 1 else 0

private theorem hsurv (x : ℕ) : survivorship p x = 1 := by
  rw [show p = (fun _ ↦ (1 : ℝ)) from rfl, survivorship_const, one_pow]

private theorem fixture : lotkaSum 2 p m 0 = 1 ∧ generationTime 2 p m 0 = 2 := by
  have hzero (x : ℕ) (_ : x ∈ Icc 1 2) (hx : x ≠ 2) : m x = 0 := by simp [m, hx]
  have h := lotkaSum_generationTime_of_single_fecundity 2 p m 0 2 (by decide) hzero
  have hS : lotkaSum 2 p m 0 = 1 := by
    rw [h.1]
    norm_num [m, hsurv]
  exact ⟨hS, by norm_num [h.2, hS]⟩

private theorem indicator_two : survivalIndicator 2 p m 0 2 = 0 := by
  rw [survivalIndicator_eq_ite 2 p m 0 2]
  norm_num

private theorem indicator_one : survivalIndicator 2 p m 0 1 = 1 / 2 := by
  rw [survivalIndicator_eq_ite 2 p m 0 1]
  norm_num [indicator_two, fixture.2, hsurv, m]

private theorem indicator_zero : survivalIndicator 2 p m 0 0 = 1 / 2 := by
  rw [survivalIndicator_eq_ite 2 p m 0 0]
  norm_num [indicator_one, p, m]

-- Only the age-two term contributes. Before it the indicator is 1/2; after it the tail is empty.
example : survivalIndicator 2 p m 0 0 = (generationTime 2 p m 0)⁻¹ ∧
    survivalIndicator 2 p m 0 1 ≤ survivalIndicator 2 p m 0 0 ∧
    survivalIndicator 2 p m 0 2 < survivalIndicator 2 p m 0 1 := by
  rw [indicator_zero, indicator_one, indicator_two, fixture.2]
  norm_num

-- A client can get the strict step directly from the positive fecundity at age two.
example : survivalIndicator 2 p m 0 2 < survivalIndicator 2 p m 0 1 := by
  have hp (a : ℕ) : 0 < p a := by norm_num [p]
  have hm (x : ℕ) : 0 ≤ m x := by by_cases hx : x = 2 <;> norm_num [m, hx]
  have hrep : ∃ x ∈ Icc 1 2, 0 < m x := ⟨2, by decide, by norm_num [m]⟩
  exact (survivalIndicator_antitone 2 p m hp hm hrep 0 fixture.1).2.2 1
    (by decide) (by norm_num [m])

end DomainsTest.Biology.Ecology.HamiltonForceOfSelection
