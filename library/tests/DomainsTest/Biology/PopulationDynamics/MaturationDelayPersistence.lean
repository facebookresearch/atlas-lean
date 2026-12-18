/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MaturationDelayPersistence
import Mathlib.Tactic.NormNum

/-! # Boundary cases for the maturation-delay model -/

open MaturationDelay Real

-- With survival one half and K = log 2, recruitment is exactly 1/4 at zero delay.
private noncomputable def halfSurvival (α : ℝ) (hα : 0 < α) : Model where
  α := α
  β := 1
  a := 1
  b := 1
  K := log 2
  p := 1 / 2
  hα := hα
  hβ := by norm_num
  ha := by norm_num
  hb := by norm_num
  hK := log_pos (by norm_num)
  hp := by norm_num
  hp₁ := by norm_num
  fecund := by rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num

private theorem recruitment_zero (α : ℝ) (hα : 0 < α) :
    (halfSurvival α hα).recruitment 0 = 1 / 4 := by
  norm_num [Model.recruitment, halfSurvival, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]

-- Equality at the threshold produces no positive fixed point.
example : ¬ ∃ x, 0 < x ∧ (halfSurvival (1 / 3) (by norm_num)).update 0 x x = x := by
  let M := halfSurvival (1 / 3) (by norm_num)
  have hm : M.recruitment 0 = 1 / 4 := recruitment_zero ..
  rw [M.exists_positive_iff (by rw [hm]; norm_num), hm]
  norm_num [M, halfSurvival]

-- A strictly supercritical choice gives the actual positive fixed population 1/6.
example : (halfSurvival (1 / 6) (by norm_num)).update 0 (1 / 6) (1 / 6) = 1 / 6 := by
  rw [Model.update, recruitment_zero]
  norm_num [halfSurvival]

-- At zero delay the two inputs are the same population, not a truncated negative index.
example (M : Model) (h : Fin 1 → ℝ) :
    M.population 0 h 1 = M.update 0 (h 0) (h 0) := by
  rw [M.population_step 0 h 0]
  exact congrArg₂ (M.update 0) (M.population_initial 0 h 0) (M.population_initial 0 h 0)

-- When the most recent history entry vanishes, a positive earlier entry still recruits.
example (M : Model) (h : Fin 2 → ℝ) (h₀ : h 0 = 1) (h₁ : h 1 = 0) :
    M.population 1 h 2 = M.recruitment 1 := by
  have hx : M.population 1 h 1 = 0 := (M.population_initial 1 h 1).trans h₁
  have hy : M.population 1 h 0 = 1 := (M.population_initial 1 h 0).trans h₀
  rw [M.population_step 1 h 0]
  change M.update 1 (M.population 1 h 1) (M.population 1 h 0) = _
  simp [Model.update, hx, hy]

-- At this peak the threshold is reached, not crossed: equality yields no persistence window.
example (τ : ℕ) (hm : (halfSurvival (1 / 3) (by norm_num)).recruitment τ < 1) :
    ¬ ∃ x, 0 < x ∧ (halfSurvival (1 / 3) (by norm_num)).update τ x x = x := by
  apply Model.no_positive_of_peak_le _ _ hm
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hr : log 2 / (log 2 + log 2) = (1 / 2 : ℝ) := by
    apply (div_eq_iff (add_pos hl hl).ne').mpr
    ring
  norm_num [halfSurvival, hr, hl.ne']
