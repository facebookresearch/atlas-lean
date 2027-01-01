/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Decision.PlanningForTheWrongPrior
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for planning for the wrong prior

* Equal priors: a best policy loses nothing.
* Two problems with numbers: priors `(3/4, 1/4)` and `(1/4, 3/4)`.
* A prior with a zero: the best policy for it has the full regret on the excluded problem.
-/

open Finset
open MathlibExt.Probability.FiniteProbability (expectation)
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.Probability.Decision.PlanningForTheWrongPrior

namespace MathlibExtTest.Probability.Decision.PlanningForTheWrongPrior

/-! ### Equal priors -/

-- A policy that is best for the true prior loses nothing against any other policy.
example {Θ P : Type*} [Fintype Θ] (V : Θ → P → ℝ) (ρ : Θ → ℝ) (π' : P)
    (hbest : ∀ π, expectation ρ (fun θ ↦ V θ π) ≤ expectation ρ (fun θ ↦ V θ π')) (π : P) :
    expectation ρ (fun θ ↦ V θ π) - expectation ρ (fun θ ↦ V θ π') ≤ 0 := by
  have h := (value_sub_value_le_tvDist (ρ := ρ) (ε := 0)
    (fun π ↦ by rw [add_zero]; exact hbest π) π).1
  simpa using h

/-! ### Two problems with numbers -/

-- Two problems and two policies: policy `π` gets `1` on problem `π` and `0` on the other.
private noncomputable def V₂ : Fin 2 → Fin 2 → ℝ := fun θ π ↦ if θ = π then 1 else 0
private noncomputable def ρ₂ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
private noncomputable def ρ₂' : Fin 2 → ℝ := ![1 / 4, 3 / 4]

-- The second policy is best for the prior `(1/4, 3/4)`; under `(3/4, 1/4)` it loses `1/2`, below
-- the bound `2 · 1 · TV = 1`.
example :
    expectation ρ₂ (fun θ ↦ V₂ θ 0) - expectation ρ₂ (fun θ ↦ V₂ θ 1) = 1 / 2 ∧
      2 * 1 * tvDist ρ₂ ρ₂' + 0 = 1 ∧
      expectation ρ₂ (fun θ ↦ V₂ θ 0) - expectation ρ₂ (fun θ ↦ V₂ θ 1) ≤
        2 * 1 * tvDist ρ₂ ρ₂' + 0 := by
  have hbest : ∀ π, expectation ρ₂' (fun θ ↦ V₂ θ π) ≤ expectation ρ₂' (fun θ ↦ V₂ θ 1) + 0 := by
    intro π
    fin_cases π <;> simp [V₂, ρ₂', expectation]; norm_num
  have hV : ∀ θ π, 0 ≤ V₂ θ π ∧ V₂ θ π ≤ 1 := by
    intro θ π
    simp only [V₂]
    split_ifs <;> norm_num
  refine ⟨?_, ?_, (value_sub_value_le_tvDist hbest 0).2 1 hV⟩
  · simp [V₂, ρ₂, expectation]
    norm_num
  · simp [ρ₂, ρ₂', tvDist, Fin.sum_univ_two]
    norm_num

-- The ratio of the priors is at most `3`: the regret of the second policy is `3/4` under
-- `(3/4, 1/4)` and `1/4` under `(1/4, 3/4)`, and its regret `1` on the first problem is at most
-- `(1/4) / (1/4)`.
example :
    expectation ρ₂ (fun θ ↦ 1 - V₂ θ 1) ≤ 3 * expectation ρ₂' (fun θ ↦ 1 - V₂ θ 1) ∧
      1 - V₂ 0 1 ≤ expectation ρ₂' (fun θ ↦ 1 - V₂ θ 1) / ρ₂' 0 := by
  have hV : ∀ θ π, V₂ θ π ≤ 1 := by
    intro θ π
    simp only [V₂]
    split_ifs <;> norm_num
  obtain ⟨hC, hone⟩ := regret_le_mul_regret (ρ := ρ₂) (ρ' := ρ₂') hV 1
  refine ⟨hC 3 fun θ ↦ ?_, hone (fun θ ↦ ?_) 0 (by simp [ρ₂'])⟩
  · fin_cases θ <;> simp [ρ₂, ρ₂'] <;> norm_num
  · fin_cases θ <;> simp [ρ₂']; norm_num

/-! ### A prior with a zero -/

-- The prior `(1, 0)` excludes the second problem: the first policy is best for it, with regret `0`
-- for that prior, and its regret on the second problem is `1`.
example :
    let V : Fin 2 → Fin 2 → ℝ := fun θ π ↦ if θ = π then 1 else 0
    let ρ : Fin 2 → ℝ := ![1, 0]
    (∀ π, expectation ρ (fun θ ↦ V θ π) ≤ expectation ρ (fun θ ↦ V θ 0)) ∧
      expectation ρ (fun θ ↦ 1 - V θ 0) = 0 ∧ 1 - V 1 0 = 1 := by
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := wrong_prior_examples (H := 1) zero_le_one
  exact ⟨h1, h2, h3⟩

/-! ### The sharp cases with numbers -/

-- With `H = 1`, the priors `(3/4, 1/4)` and `(1/2, 1/2)` are at distance `1/4` and the loss is
-- `1/2`; the priors `(1, 0)` and `(1/4, 3/4)` have the regret ratio `4`.
example :
    let V : Fin 2 → Fin 2 → ℝ := fun θ π ↦ if θ = π then 1 else 0
    tvDist ![1 / 2 + 1 / 4, 1 / 2 - 1 / 4] ![1 / 2 + 0, 1 / 2 - 0] = 1 / 4 ∧
      expectation ![1 / 2 + 1 / 4, 1 / 2 - 1 / 4] (fun θ ↦ V θ 0) -
        expectation ![1 / 2 + 1 / 4, 1 / 2 - 1 / 4] (fun θ ↦ V θ 1) = 2 * 1 * (1 / 4) ∧
      expectation ![1, 0] (fun θ ↦ 1 - V θ 1) =
        4 * expectation ![1 / 4, 1 - 1 / 4] (fun θ ↦ 1 - V θ 1) := by
  intro V
  obtain ⟨-, -, hloss, hratio, -⟩ := wrong_prior_examples (H := 1) zero_le_one
  obtain ⟨htv, hl⟩ := hloss (1 / 4) (by norm_num) (by norm_num)
  refine ⟨htv, ?_, (hratio 4 (by norm_num)).2.1⟩
  exact hl.trans (by rw [htv])

end MathlibExtTest.Probability.Decision.PlanningForTheWrongPrior
