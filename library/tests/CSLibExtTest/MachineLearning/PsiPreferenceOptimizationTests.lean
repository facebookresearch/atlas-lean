/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PsiPreferenceOptimization
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

open Cslib.MachineLearning
open Cslib.MachineLearning.PsiPreferenceOptimization

/-! # Tests for the Ψ-preference optimization objective

The transformed preference of an action at the data `μ₂`, `p₂` below, under the identity
transform and under a transform that doubles; the identity transform gives the IPO objective,
and the objective is a KL-regularized reward objective. -/

/-- A behaviour policy on two actions, playing the first with probability `1 / 3`. -/
noncomputable def μ₂ : Unit → PMF (Fin 2) :=
  fun _ => PMF.ofFintype (fun y => if y = 0 then 1 / 3 else 2 / 3) (by
    rw [Fin.sum_univ_two]
    norm_num
    rw [show (3 : ENNReal)⁻¹ = 1 / 3 by rw [one_div], ENNReal.div_add_div_same]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num))

@[simp] theorem μ₂_apply (y : Fin 2) : μ₂ () y = if y = 0 then 1 / 3 else 2 / 3 := rfl

/-- A preference probability on two actions: the second is preferred to the first with
probability `3 / 4`, and each action ties with itself. -/
noncomputable def p₂ : Unit → Fin 2 → Fin 2 → ℝ := fun _ y y' =>
  if y = y' then 1 / 2 else if y = 1 then 3 / 4 else 1 / 4

-- The transformed preference averages `Ψ ∘ p` over the behaviour policy: with `Ψ` doubling,
-- the first action scores `2 * (1/3 * 1/2 + 2/3 * 1/4) = 2/3`.
example : transformedPreference (fun t => 2 * t) p₂ μ₂ ((), 0) = 2 / 3 := by
  simp [transformedPreference, p₂, Fin.sum_univ_two]
  norm_num

-- With the identity transform the same action scores its total preference `1/3`.
example : totalPreference p₂ μ₂ ((), 0) = 1 / 3 := by
  simp [totalPreference, p₂, Fin.sum_univ_two]
  norm_num

-- The second action is preferred, so its total preference is larger.
example : totalPreference p₂ μ₂ ((), 0) < totalPreference p₂ μ₂ ((), 1) := by
  simp [totalPreference, p₂, Fin.sum_univ_two]
  norm_num

-- For the identity transform the ΨPO objective is the IPO objective, the KL-regularized
-- objective of the total preference.
example {X Y : Type} [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : PMF X) (p : X → Y → Y → ℝ) (μ πref π : X → PMF Y) (τ : ℝ) :
    objective ρ id p μ πref τ π =
      KLRegularizedReward.objective ρ (totalPreference p μ) πref τ π :=
  objective_id ρ p μ πref τ π

-- The ΨPO objective is a KL-regularized reward objective, so it is less than `⊤` for `τ = 1`.
example {X Y : Type} [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : PMF X) (Ψ : ℝ → ℝ) (p : X → Y → Y → ℝ) (μ πref π : X → PMF Y) :
    objective ρ Ψ p μ πref 1 π < ⊤ :=
  KLRegularizedReward.objective_lt_top ρ _ πref π zero_le_one
