/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.IterativeDeepeningAStar

/-!
# Tests for iterative-deepening A*

* A pass cuts off a node whose value exceeds the threshold and reports that value.
* On a problem with one step of cost one to the goal and the zero heuristic, the first pass,
  with threshold `0`, reports `1`, and the second pass returns the plan: IDA* uses the
  thresholds `[0, 1]`.
* `idaStar_optimal` applies to that problem, whose optimal cost is `1`.
* When the first action in the order leads to a goal of cost `2` and the second to a goal of
  cost `1`, IDA* with the zero heuristic returns the cheaper goal, with thresholds `[0, 1]`.
-/

set_option autoImplicit false

open scoped NNReal ENNReal

namespace Cslib.Planning.DeterministicSearch.IterativeDeepeningAStar

-- One action of cost one, from `false` to the goal `true`; no action at `true`.
private def oneStep : Problem Bool where
  initial := false
  Action := fun s => match s with
    | false => Unit
    | true => Empty
  step := fun _ _ => true
  goal := fun s => s = true
  goalDecidable := inferInstance
  stepCost := fun _ _ => 1

private abbrev oneStepActions : ∀ s, FinEnum (oneStep.Action s)
  | false => (inferInstance : FinEnum Unit)
  | true => (inferInstance : FinEnum Empty)

private theorem toList_initial :
    @FinEnum.toList (oneStep.Action oneStep.initial) (oneStepActions oneStep.initial) = [()] :=
  rfl

-- The plan taking the one action.
private def oneStepPlan : oneStep.Solution oneStep.initial :=
  ⟨.cons (s := false) () (.nil true), rfl⟩

example (t g : ℝ≥0) (s : Bool) (hcut : t < g + 2) :
    bounded oneStep oneStepActions (fun _ => 2) t 0 s g = (none, ((g + 2 : ℝ≥0) : ℝ≥0∞)) := by
  simp [bounded, hcut]

example : run oneStep oneStepActions (fun _ => 0) 1 0 = (some oneStepPlan, [0, 1]) := by
  simp only [run, bounded, toList_initial]
  simp [visit, bounded, oneStep, oneStepPlan]

private theorem oneStepPlan_cost : oneStepPlan.1.cost = 1 := by
  simp [oneStepPlan, oneStep, Problem.Plan.cost]

private theorem oneStep_optimalCost :
    oneStep.optimalCost oneStep.initial = oneStepPlan.1.cost := by
  rw [oneStepPlan_cost]
  refine le_antisymm (Problem.optimalCost_le oneStepPlan |>.trans_eq (by rw [oneStepPlan_cost]))
    (le_iInf fun ⟨p, hp⟩ => ?_)
  cases p with
  | nil => exact absurd hp (by simp [oneStep, Problem.Plan.endState])
  | cons a tail =>
    change (1 : ℝ≥0∞) ≤ ((oneStep.stepCost false a + tail.cost : ℝ≥0) : ℝ≥0∞)
    exact ENNReal.coe_le_coe.2 (by simp [oneStep])

example : ∃ (N : ℕ) (p : oneStep.Solution oneStep.initial) (thresholds : List ℝ≥0),
    (∀ n, N ≤ n → run oneStep oneStepActions (fun _ => 0) n 0 = (some p, thresholds)) ∧
    thresholds.head? = some 0 ∧ p.1.cost = 1 := by
  obtain ⟨-, N, p, ts, hrun, hhead, -, -, hcost⟩ :=
    idaStar_optimal oneStepActions (fun _ _ => ⟨1, one_pos, by simp [oneStep]⟩) (fun _ => 0)
      (fun _ => by simp) oneStepPlan oneStep_optimalCost
  exact ⟨N, p, ts, hrun, hhead, hcost.trans oneStepPlan_cost⟩

-- The states of a problem with a costlier goal first in the order of the actions.
private inductive Spot where
  | start | far | near
  deriving DecidableEq

-- From `start`, action `0` reaches the goal `far` at cost two and action `1` the goal `near` at
-- cost one; the goals have no actions.
private def twoGoals : Problem Spot where
  initial := .start
  Action := fun s => match s with
    | .start => Fin 2
    | .far => Empty
    | .near => Empty
  step := fun s a => match s, a with
    | .start, 0 => .far
    | .start, 1 => .near
  goal := fun s => s ≠ .start
  goalDecidable := inferInstance
  stepCost := fun s a => match s, a with
    | .start, 0 => 2
    | .start, 1 => 1

private abbrev twoGoalsActions : ∀ s, FinEnum (twoGoals.Action s)
  | .start => (inferInstance : FinEnum (Fin 2))
  | .far => (inferInstance : FinEnum Empty)
  | .near => (inferInstance : FinEnum Empty)

private theorem twoGoals_toList_initial :
    @FinEnum.toList (twoGoals.Action twoGoals.initial) (twoGoalsActions twoGoals.initial) =
      ([0, 1] : List (Fin 2)) :=
  rfl

private theorem twoGoals_step_zero : twoGoals.step twoGoals.initial (0 : Fin 2) = Spot.far :=
  rfl

private theorem twoGoals_step_one : twoGoals.step twoGoals.initial (1 : Fin 2) = Spot.near :=
  rfl

private theorem twoGoals_cost_zero : twoGoals.stepCost twoGoals.initial (0 : Fin 2) = 2 :=
  rfl

private theorem twoGoals_cost_one : twoGoals.stepCost twoGoals.initial (1 : Fin 2) = 1 :=
  rfl

-- The plan taking action `1` to the cheaper goal `near`.
private def nearPlan : twoGoals.Solution twoGoals.initial :=
  ⟨.cons (s := Spot.start) (1 : Fin 2) (.nil Spot.near), show Spot.near ≠ Spot.start by decide⟩

example : run twoGoals twoGoalsActions (fun _ => 0) 1 0 = (some nearPlan, [0, 1]) := by
  simp only [run, bounded, twoGoals_toList_initial]
  norm_num [visit, bounded, twoGoals_step_zero, twoGoals_step_one, twoGoals_cost_zero,
    twoGoals_cost_one, twoGoals, nearPlan]
  rfl

end Cslib.Planning.DeterministicSearch.IterativeDeepeningAStar
