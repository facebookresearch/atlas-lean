/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HamiltonForceOfSelection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regression tests for Hamilton's log-survival sensitivity -/

open Filter Finset Real Topology
open Domains.Biology.Ecology.HamiltonFecunditySensitivity
open Domains.Biology.Ecology.HamiltonForceOfSelection

private theorem singleton_lotka (s : ℝ) : lotkaSum 1 (fun _ ↦ 1) (fun _ ↦ 1) s = exp (-s) := by
  rw [(lotkaSum_generationTime_of_single_fecundity 1 (fun _ ↦ 1) (fun _ ↦ 1) s 1
    (by simp) (fun x hx hne ↦ (hne (by simpa using hx)).elim)).1, survivorship_const]
  norm_num

private theorem singleton_time : generationTime 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 = 1 := by
  rw [(lotkaSum_generationTime_of_single_fecundity 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 1
    (by simp) (fun x hx hne ↦ (hne (by simpa using hx)).elim)).2, singleton_lotka]
  simp

-- With only one fertile age, the root is exactly u if age-zero survival is shifted.
example (u : ℝ) : lotkaSum 1 (scaleSurvival (fun _ ↦ 1) 0 u) (fun _ ↦ 1) (id u) = 1 := by
  rw [id_eq, lotkaSum_scaleSurvival, singleton_lotka]
  norm_num [survivorship_const, exp_neg]
  calc
    _ = exp u * (exp u)⁻¹ := by ring
    _ = _ := mul_inv_cancel₀ (exp_pos u).ne'

example : HasDerivAt (id : ℝ → ℝ) 1 0 := hasDerivAt_id 0

-- A shift at the final age has no effect, so the constant zero root has slope zero.
example (u : ℝ) : lotkaSum 1 (scaleSurvival (fun _ ↦ 1) 1 u) (fun _ ↦ 1) 0 = 1 := by
  rw [lotkaSum_scaleSurvival, singleton_lotka, show Icc (1 + 1 : ℕ) 1 = ∅ by decide]
  norm_num

example : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 0

private theorem singleton_indicator : survivalIndicator 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 0 = 1 := by
  have h := (survivalIndicator_antitone 1 (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_le_one) ⟨1, by simp, zero_lt_one⟩ 0
    (by rw [singleton_lotka]; simp)).1 0 (by simp)
  simpa only [singleton_time, inv_one] using h

-- The new API returns the independently calculated slope on the same life table.
example : ∃ R : ℝ → ℝ, R 0 = 0 ∧
    (∀ᶠ u in 𝓝 0, lotkaSum 1 (scaleSurvival (fun _ ↦ 1) 0 u) (fun _ ↦ 1) (R u) = 1) ∧
    HasDerivAt R 1 0 := by
  simpa only [singleton_indicator] using
    hasDerivAt_root_log_survival 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (fun _ ↦ zero_le_one) ⟨1, by simp, zero_lt_one⟩ 0 (by rw [singleton_lotka]; simp) 0
