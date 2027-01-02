/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.OpenLoopPlanning
import Mathlib.Tactic

/-!
# Open-loop planning: tests

* Two actions and one step (`K = 2`, `H = 1`), one episode per action and `γ = 1/2`: the bound of
  uniform planning is `1/2 + √(2 log 4)/2`.
* Four actions, `γ = 3/4` and one step: the bound for `γ √K > 1` is `(9/4)(1 + √(4 log 4))`.
* The needle of length `1` on two actions: the loss is `0` at the rewarded action and `γ` at the
  other one.
* A planner with no query: the losses in the two needles of length `1` add up to at least `γ`,
  and they are `γ` and `0`.
* A planner with one query on two actions: some needle of length `2` gives it loss at least
  `γ²/4`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.OpenLoopPlanningTests

open Finset MeasureTheory ProbabilityTheory Cslib Cslib.Algorithms.Lean.OpenLoopPlanning

/-! ### Uniform planning with two actions and one step -/

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : List (Fin 2) → ℝ} (hμ : ∀ l, 0 ≤ μ l ∧ μ l ≤ 1)
    {Y : (Fin 1 → Fin 2) → Fin 1 → ℕ → Ω → ℝ} (hY01 : ∀ a i t ω, Y a i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hYm : ∀ a i t, Measurable (Y a i t))
    (hYμ : ∀ a i t, t < 1 → ∫ ω, Y a i t ω ∂P = μ ((List.ofFn a).take (t + 1)))
    (hind : ∀ t < 1, iIndepFun (fun p : (Fin 1 → Fin 2) × Fin 1 ↦ Y p.1 p.2 t) P)
    (â : Ω → Fin 1 → Fin 2) (hâ : ∀ ω a, score (1 / 2) Y a ω ≤ score (1 / 2) Y (â ω) ω) :
    ∫ ω, loss μ (1 / 2) (â ω ⟨0, Nat.one_pos⟩) ∂P ≤ 1 / 2 + √(2 * Real.log 4) / 2 := by
  have h := (integral_loss_uniform_le le_rfl le_rfl hμ (by norm_num) (by norm_num) hY01 hYm hYμ
    hind â hâ).1
  refine h.trans (le_of_eq ?_)
  norm_num
  ring

/-! ### The bound for `γ √K > 1`: four actions and one step -/

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : List (Fin 4) → ℝ} (hμ : ∀ l, 0 ≤ μ l ∧ μ l ≤ 1)
    {Y : (Fin 1 → Fin 4) → Fin 1 → ℕ → Ω → ℝ} (hY01 : ∀ a i t ω, Y a i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hYm : ∀ a i t, Measurable (Y a i t))
    (hYμ : ∀ a i t, t < 1 → ∫ ω, Y a i t ω ∂P = μ ((List.ofFn a).take (t + 1)))
    (hind : ∀ t < 1, iIndepFun (fun p : (Fin 1 → Fin 4) × Fin 1 ↦ Y p.1 p.2 t) P)
    (â : Ω → Fin 1 → Fin 4) (hâ : ∀ ω a, score (3 / 4) Y a ω ≤ score (3 / 4) Y (â ω) ω) :
    ∫ ω, loss μ (3 / 4) (â ω ⟨0, Nat.one_pos⟩) ∂P ≤ 9 / 4 * (1 + √(4 * Real.log 4)) := by
  have hs : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := (integral_loss_uniform_le le_rfl le_rfl hμ (by norm_num) (by norm_num) hY01 hYm hYμ
    hind â hâ).2 (by push_cast; rw [hs]; norm_num) rfl
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [hs]
  norm_num
  ring

/-! ### The needle of length `1` -/

example (γ : ℝ) (hγ : 0 ≤ γ) : loss (needle ![(1 : Fin 2)]) γ 1 = 0 := by
  rw [loss_needle le_rfl _ hγ]
  simp

example (γ : ℝ) (hγ : 0 ≤ γ) : loss (needle ![(1 : Fin 2)]) γ 0 = γ := by
  rw [loss_needle le_rfl _ hγ]
  simp

/-! ### A planner with no query -/

example (γ : ℝ) (hγ : 0 ≤ γ) :
    γ ≤ ∑ b : Fin 1 → Fin 2,
      loss (needle b) γ ((pure 0 : FreeM (SeqQuery 2) (Fin 2)).eval (rewardOracle (needle b))) := by
  have h := (exists_needle_loss_ge (K := 2) (h := 1) (M := 0) le_rfl hγ (Θ := Unit) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (by simp) (fun _ ↦ pure 0) (fun _ ↦ by simp)).1
  norm_num at h
  simpa using h

example (γ : ℝ) (hγ : 0 ≤ γ) :
    loss (needle ![(1 : Fin 2)]) γ
        ((pure 0 : FreeM (SeqQuery 2) (Fin 2)).eval (rewardOracle (needle ![(1 : Fin 2)]))) = γ ∧
      loss (needle ![(0 : Fin 2)]) γ
        ((pure 0 : FreeM (SeqQuery 2) (Fin 2)).eval (rewardOracle (needle ![(0 : Fin 2)]))) =
        0 := by
  simp only [FreeM.eval_pure, loss_needle le_rfl _ hγ]
  simp

/-! ### A planner with one query -/

-- Play the constant sequence of action `0`, and output `0` if the first reward is `1`, else `1`.
private noncomputable def onePlay : FreeM (SeqQuery 2) (Fin 2) :=
  FreeM.lift (SeqQuery.play fun _ ↦ 0) >>= fun r ↦ pure (if r 0 = 1 then 0 else 1)

example : onePlay.countQueries (rewardOracle 0) = 1 := by
  simp [onePlay]

example (γ : ℝ) (hγ : 0 ≤ γ) : ∃ b : Fin 2 → Fin 2, γ ^ 2 / 4 ≤
    ∑ _θ : Unit, 1 * loss (needle b) γ (onePlay.eval (rewardOracle (needle b))) := by
  have h := (exists_needle_loss_ge (K := 2) (h := 2) (M := 1) (by norm_num) hγ (Θ := Unit)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) (by simp) (fun _ ↦ onePlay)
    (fun _ ↦ by simp [onePlay])).2.2 0 le_rfl le_rfl rfl
  simpa using h

end CSLibExtTest.Algorithms.Lean.MDP.OpenLoopPlanningTests
