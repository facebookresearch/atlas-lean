/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ModelRouting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for sending a prompt to the large model for the gain

* Hard and easy prompts with `h = 1/5`, `e = 3/5` and the budget `1/4`: the accuracy without
  routing is `2/5`; sending the least sure prompts keeps `2/5`, sending at random gives `9/20`,
  and sending easy prompts gives `1/2`, the most possible.
* The same prompts with the wrong estimate `ĝ = (2/5, 0)` of the gain `(0, 2/5)`, within `2/5`:
  the router of the estimate sends the hard prompt with probability `1/2`, and no router within
  the budget is more accurate by more than `1/5`.
* A large model with the same success probability `4/5` on three prompts of success probabilities
  `1/5`, `2/5` and `3/5` for the small model: sending the least sure prompt is optimal for the
  budget `1/3`.
-/

namespace CSLibExtTest.MachineLearning.ModelRouting

open Cslib.MachineLearning.ModelRouting

/-- Hard and easy prompts with `h = 1/5`, `e = 3/5` and the budget `1/4`: the three routers have
accuracies `2/5`, `9/20` and `1/2`, and no router within the budget does better than `1/2`. -/
example :
    routingAccuracy (fun _ ↦ 1 / 2) ![1 / 5, 3 / 5] ![1 / 5, 1] ![1 / 2, 0] = 2 / 5 ∧
    routingAccuracy (fun _ ↦ 1 / 2) ![1 / 5, 3 / 5] ![1 / 5, 1] (fun _ ↦ 1 / 4) = 9 / 20 ∧
    routingAccuracy (fun _ ↦ 1 / 2) ![1 / 5, 3 / 5] ![1 / 5, 1] ![0, 1 / 2] = 1 / 2 ∧
    ∀ ψ : Fin 2 → ℝ, (∀ x, ψ x ∈ Set.Icc 0 1) → routingCost (fun _ ↦ 1 / 2) ψ ≤ 1 / 4 →
      routingAccuracy (fun _ ↦ 1 / 2) ![1 / 5, 3 / 5] ![1 / 5, 1] ψ ≤ 1 / 2 := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2, h3, h4⟩ :=
    hard_easy_routing (h := 1 / 5) (e := 3 / 5) (ρ := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h0 : routingAccuracy (fun _ ↦ 1 / 2) ![1 / 5, 3 / 5] ![1 / 5, 1] 0 = 2 / 5 := by
    simp [routingAccuracy]; norm_num
  norm_num [h0] at h1 h2 h3
  refine ⟨h1, h2, h3, fun ψ hψ hψc ↦ ?_⟩
  have h := h4 ψ hψ hψc
  norm_num at h
  linarith

/-- The wrong estimate `(2/5, 0)` of the gain `(0, 2/5)`: the router that sends the hard prompt
with probability `1/2` loses at most `1/5` against every router within the budget `1/4`. -/
example (ψ : Fin 2 → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc 0 1)
    (hψc : routingCost (fun _ ↦ 1 / 2) ψ ≤ 1 / 4) :
    routingAccuracy (fun _ ↦ 1 / 2) ![1 / 5, 3 / 5] ![1 / 5, 1] ψ ≤ 3 / 5 := by
  have h := estimated_gain_router_le (m := fun _ ↦ 1 / 2) (q := ![1 / 5, 3 / 5]) (Q := ![1 / 5, 1])
    (ĝ := ![2 / 5, 0]) (ε := 2 / 5) (ρ := 1 / 4) (t := 2 / 5) (φ := ![1 / 2, 0])
    (fun _ ↦ by norm_num) (fun x ↦ by fin_cases x <;> norm_num [abs_of_nonneg])
    (fun x ↦ by fin_cases x <;> norm_num) (by simp [routingCost]; norm_num) (by norm_num)
    (fun x hx ↦ by fin_cases x <;> norm_num at hx)
    (fun x hx ↦ by
      fin_cases x
      · norm_num at hx
      · simp)
    (fun _ ↦ by simp [routingCost]; norm_num) ψ hψ hψc
  have h0 : routingAccuracy (fun _ ↦ 1 / 2) ![1 / 5, 3 / 5] ![1 / 5, 1] ![1 / 2, 0] = 2 / 5 := by
    simp [routingAccuracy]; norm_num
  rw [h0] at h
  linarith

/-- A large model with the same success probability `4/5`: sending the least sure of three prompts
is optimal for the budget `1/3`. -/
example (ψ : Fin 3 → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc 0 1)
    (hψc : routingCost (fun _ ↦ 1 / 3) ψ ≤ 1 / 3) :
    routingAccuracy (fun _ ↦ 1 / 3) ![1 / 5, 2 / 5, 3 / 5] (fun _ ↦ 4 / 5) ψ ≤
      routingAccuracy (fun _ ↦ 1 / 3) ![1 / 5, 2 / 5, 3 / 5] (fun _ ↦ 4 / 5) ![1, 0, 0] :=
  doubt_router_optimal (fun _ ↦ by norm_num) (fun _ _ h ↦ by linarith)
    (fun x y hxy hy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all <;> norm_num at hxy)
    (fun x _ ↦ by fin_cases x <;> norm_num)
    (Or.inl (by simp [routingCost, Fin.sum_univ_three])) ψ hψ hψc

end CSLibExtTest.MachineLearning.ModelRouting
