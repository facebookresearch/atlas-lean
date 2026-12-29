/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.ProducerGrazerFeedingEffort
import Mathlib.Tactic.NormNum

/-! # Tests of the costly-effort producer–grazer model -/

@[expose] public section

open ProducerGrazer

private noncomputable def model : Parameters where
  b := 1
  K := 4
  P := 8
  q := 1 / 2
  θ := 1
  e := 1 / 2
  μ := 1
  τ := 1 / 16
  d := 1
  b_pos := by norm_num
  K_pos := by norm_num
  P_pos := by norm_num
  q_pos := by norm_num
  θ_pos := by norm_num
  e_pos := by norm_num
  μ_pos := by norm_num
  τ_pos := by norm_num
  d_pos := by norm_num

-- Light-limited, tied, and phosphorus-limited ceilings in the same system.
example : model.capacity 0 = 4 ∧ model.capacity 6 = 4 ∧ model.capacity 7 = 2 := by
  norm_num [Parameters.capacity, model, min_def]

-- The light-limited state is an equilibrium; raising grazer biomass makes the producer decline.
example : model.biomassRates 4 0 1 = 0 := by
  apply (model.grazerFree_equilibrium_iff 4 1).2
  right
  norm_num [Parameters.capacity, model, min_def]

example : (model.biomassRates 4 7 1).1 < 0 := by
  rw [model.producerRate_eq (by norm_num) (by norm_num [model])]
  change 1 * 4 * min (1 - 4 / 4) (1 - 4 / ((8 - 1 * 7) / (1 / 2))) -
    (1 * 1 * 4 / (1 + 1 * 1 * (1 / 16) * 4)) * 7 < (0 : ℝ)
  norm_num [min_def]

-- The grazer cannot invade at carrying capacity, although increasing effort increases fitness.
example : model.fitness 4 0 1 = -(2 / 5) ∧ HasDerivAt (model.fitness 4 0) (7 / 25) 1 := by
  constructor
  · rw [model.fitness_eq (by norm_num)]
    change (1 / 2) * min 1 (((8 - 1 * 0) / 4) / 1) *
      (1 * 1 * 4 / (1 + 1 * 1 * (1 / 16) * 4)) - 1 - 1 = _
    norm_num [min_def]
  · convert model.hasDerivAt_fitness (x := 4) (z := 1) (by norm_num) (by norm_num) 0 using 1
    change (7 / 25 : ℝ) =
      (1 / 2) * (1 * min 4 ((8 - 1 * 0) / 1) / (1 + 1 * 1 * (1 / 16) * 4) ^ 2) - 1
    norm_num [min_def]

-- Differentiating the entire effort rate at its lower endpoint retains the positive gradient.
example : HasDerivAt (model.effortRate 1 1 2 4 0) (7 / 25) 1 := by
  convert model.hasDerivAt_effortRate_lower (x := 4) (l := 1) (by norm_num) (by norm_num)
    1 2 0 using 1
  norm_num [Parameters.gradient, Parameters.food, Parameters.saturationDenominator, model, min_def]

-- Shifting the lower endpoint from one to two reverses the sign of the derivative.
example : HasDerivAt (model.effortRate 1 2 3 4 0) (-(1 / 9)) 2 := by
  convert model.hasDerivAt_effortRate_lower (x := 4) (l := 2) (by norm_num) (by norm_num)
    1 3 0 using 1
  norm_num [Parameters.gradient, Parameters.food, Parameters.saturationDenominator, model, min_def]

-- The margin is limited by feeding parameters far from exhaustion and by initial stock near it.
example : model.phosphorusMargin 1 = 2 ∧ model.phosphorusMargin (15 / 2) = 1 / 2 := by
  norm_num [Parameters.phosphorusMargin, model, min_def]

-- A state strictly inside both upper bounds has a forward solution even very near exhaustion.
example : ∃ w : ℝ → ℝ × ℝ, w 0 = (1, 15 / 2) ∧ ∀ t ≥ 0, (w t).2 ≤ 15 / 2 := by
  obtain ⟨w, h₀, _, hb, _⟩ := model.fixed_global (z := 1) (by norm_num)
    (x₀ := 1) (y₀ := 15 / 2) (by norm_num [Parameters.capacity, model, min_def])
    (by norm_num [model])
  refine ⟨w, h₀, fun t ht => ?_⟩
  have hg := (hb t ht).2.2.2
  norm_num [Parameters.phosphorusMargin, model, min_def] at hg
  linarith

-- Positive effort rules out a coexistence equilibrium at capacity.
example : model.biomassRates 2 7 1 ≠ 0 := by
  intro h
  have hx := ((model.coexistence_equilibrium_iff (x := 2) (y := 7) (z := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [model])).mp h).1
  norm_num [Parameters.capacity, model, min_def] at hx

-- Both endpoints are stationary for the effort equation, unlike an interior effort at extinction.
example : model.effortRate 1 1 2 0 0 1 = 0 ∧ model.effortRate 1 1 2 0 0 2 = 0 ∧
    model.effortRate 1 1 2 0 0 (3 / 2) = -(1 / 4) := by
  change _ ∧ _ ∧ 1 * (2 - 3 / 2) * (3 / 2 - 1) *
    ((1 / 2) * (1 * min 0 ((8 - 1 * 0) / 1) /
      (1 + 1 * (3 / 2) * (1 / 16) * 0) ^ 2) - 1) = -(1 / 4 : ℝ)
  norm_num [Parameters.effortRate, min_def]
