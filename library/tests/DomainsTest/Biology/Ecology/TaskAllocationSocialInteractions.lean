/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TaskAllocation.SocialInteractions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Ecology.TaskAllocation.SocialInteractions`

A colony with two task groups, `r = 10`, `b = 1`, `s = 2`, mortalities `(1, 2)` and unit
thresholds, demand growths and efficiencies, so that `D̂₁ = D̂₂ = 1` and `κ = 1 / 2`:
* `ResponseThresholdColony.social_interactions_effect` applies to it; since
  `μ₁ / μ₂ = 1 / 2 < D̂₂ / D̂₁ = 1`, every equilibrium with workers of the full model has an inside
  allocation in `(1 / 2, 1 / (1 + √(1 / 2)))`;
* `x₁ˢᴵ = 1 / 2` and `1 / 2 < x₁ᴺˢ`;
* the empty colony with every worker inside and demands `(5, 5)` is an equilibrium of the model
  without social switching, with inside allocation `1 ≠ x₁ᴺˢ`: the clause on its equilibria needs
  `N ≠ 0`.
-/

namespace DomainsTest.Biology.Ecology.TaskAllocationSocialInteractions

open Domains.Biology.Ecology.TaskAllocation
open Domains.Biology.Ecology.TaskAllocation.ResponseThresholdColony

/-- The test colony. -/
noncomputable def P₀ : ResponseThresholdColony (Fin 2) :=
  ⟨10, 1, 2, ![1, 2], ![1, 1], ![1, 1], ![1, 1]⟩

theorem P₀_positive : P₀.Positive := by
  refine ⟨by norm_num [P₀], by norm_num [P₀], by norm_num [P₀], fun i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> norm_num [P₀]

theorem P₀_condition : P₀.alleeGap (P₀.μ 1) (P₀.criticalSize (P₀.μ 1)) < 0 := by
  rw [alleeGap_criticalSize_neg_iff rfl (by norm_num [P₀])]
  norm_num [P₀]

theorem P₀_relativeDemand (i : Fin 2) : P₀.relativeDemand i = 1 := by
  fin_cases i <;> norm_num [P₀, relativeDemand]

/-- Every equilibrium with workers of the full model of the test colony has an inside allocation
between `1 / 2` and `1 / (1 + √(1 / 2))`. -/
example : ∀ w ∈ stateSpace (Fin 2), w.1 ≠ 0 → P₀.colonyField w = 0 →
    1 / 2 < w.2.1 0 ∧ w.2.1 0 < 1 / (1 + √(1 / 2)) := by
  have h := social_interactions_effect P₀_positive rfl (by norm_num [P₀]) P₀_condition
  simp only [P₀_relativeDemand] at h
  obtain ⟨-, -, ⟨-, -, -, -, hcase⟩⟩ := h
  intro w hw hN heq
  have := hcase (by norm_num [P₀]) w hw hN heq
  norm_num [P₀] at this ⊢
  exact this

/-- `x₁ᴺˢ = 1 / (1 + √(1 / 2))` lies above `1 / 2`, so the inside task gets more workers than the
outside one without social switching. -/
example : 1 / 2 < 1 / (1 + √(1 / 2 : ℝ)) := by
  have h : √(1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  rw [one_div_lt_one_div (by norm_num) (by positivity)]
  linarith

/-- The empty colony with every worker inside and demands `(5, 5)` is an equilibrium of the model
without social switching. -/
example : P₀.noSocialField (0, ![1, 0], ![5, 5]) = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [noSocialField]
  · funext i
    fin_cases i <;> simp [noSocialField, totalStimulus, recruitment, P₀, Fin.sum_univ_two] <;>
      norm_num
  · funext i
    fin_cases i <;> simp [noSocialField]

end DomainsTest.Biology.Ecology.TaskAllocationSocialInteractions
