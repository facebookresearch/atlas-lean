/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.AStarTreeSearch
import Mathlib.Tactic.NormNum

/-! Tests for A* tree search: hand-traced runs on a three-state problem, with an admissible and
with an overestimating heuristic, and the optimality theorem applied to the admissible one. -/

set_option autoImplicit false

open scoped NNReal ENNReal

namespace Cslib.Planning.DeterministicSearch.AStarTreeSearchTests

open Cslib.Planning.DeterministicSearch
open Cslib.Planning.DeterministicSearch.BestFirst

private inductive Spot where
  | start | mid | goal
  deriving DecidableEq

-- From `start`, action `false` goes to `mid` (cost 1) and `true` straight to `goal` (cost 3);
-- every other step goes to `goal` at cost 1. The cheapest solution is `start → mid → goal`.
private def spotStep : Spot → Bool → Spot
  | .start, false => .mid
  | .start, true => .goal
  | .mid, _ => .goal
  | .goal, _ => .goal

private def spotCost : Spot → Bool → ℝ≥0
  | .start, true => 3
  | _, _ => 1

private abbrev spot : Problem Spot :=
  Problem.mk .start (fun _ => Bool) spotStep (· = .goal) (fun _ => inferInstance) spotCost

-- Both actions are enumerated, `false` first.
private abbrev spotBoolEnum : FinEnum Bool :=
  FinEnum.ofNodupList [false, true] (by intro b; cases b <;> decide) (by decide)

private abbrev spotProblemEnum (s₀ : Spot) (step : Spot → Bool → Spot) (goal : Spot → Prop)
    (decGoal : DecidablePred goal) (cost : Spot → Bool → ℝ≥0) (v : Spot) :
    FinEnum ((Problem.mk s₀ (fun _ => Bool) step goal decGoal cost).Action v) := spotBoolEnum

private abbrev spotEnum (v : Spot) : FinEnum (spot.Action v) :=
  spotProblemEnum .start spotStep (· = .goal) (fun _ => inferInstance) spotCost v

private theorem spotEnum_toList (v : Spot) : @FinEnum.toList _ (spotEnum v) = [false, true] :=
  rfl

-- The exact remaining cost: an admissible (indeed consistent) heuristic.
private def spotH : Spot → ℝ≥0
  | .start => 2
  | .mid => 1
  | .goal => 0

-- Overestimates the cost from `mid`, which hides the cheap solution.
private def badH : Spot → ℝ≥0
  | .start => 2
  | .mid => 5
  | .goal => 0

private noncomputable def spotSearch (h : Spot → ℝ≥0) (fuel : ℕ) :=
  @aStarTree Spot spot _ spotEnum h fuel

private def cheapPlan : spot.Plan spot.initial := .cons false (.cons false (.nil Spot.goal))

private def directPlan : spot.Plan spot.initial := .cons true (.nil Spot.goal)

local macro "replay_spot" : tactic => `(tactic|
  (norm_num [spotSearch, aStarTree, bestFirst_eq_run, Frontier.initial_tree, run_zero, run_succ,
      Frontier.advance_eq, Frontier.select_eq, Frontier.expand_eq, Frontier.enqueue_tree,
      Node.state_mk, Node.cost_mk, spotH, badH, spotStep, spotCost, cheapPlan, directPlan,
      spotEnum_toList, id, List.foldl, List.append, List.map, List.zipIdx, HAppend.hAppend,
      Append.append, -List.append_eq, List.drop, List.head?, List.eraseIdx, List.min?, min_def,
      Prod.Lex.le_iff]
   try rfl))

-- With the admissible heuristic the third removal selects the goal reached through `mid`.
example : spotSearch spotH 2 = .exhausted := by
  replay_spot

example : spotSearch spotH 3 = .success cheapPlan 2 := by
  replay_spot

-- Any larger fuel gives the same answer, since the third removal ends the search.
private theorem aStarTree_spotH (fuel : ℕ) :
    spotSearch spotH (fuel + 3) = .success cheapPlan 2 := by
  replay_spot

-- With the overestimate the direct solution of cost 3 is returned after two removals.
example : spotSearch badH 2 = .success directPlan 3 := by
  replay_spot

-- A heuristic with `h s ≤ c(s, a) + h (step s a)` everywhere and `0` at goals is admissible.
private theorem spotH_le_cost {s : Spot} (q : spot.Plan s) (hq : spot.goal q.endState) :
    spotH s ≤ q.cost := by
  induction q with
  | nil s =>
    change s = Spot.goal at hq
    subst hq
    simp [spotH]
  | cons a tail ih =>
    rename_i s
    have hcons : spotH s ≤ spotCost s a + spotH (spotStep s a) := by
      cases s <;> cases a <;> norm_num [spotH, spotCost, spotStep]
    exact hcons.trans (add_le_add le_rfl (ih hq))

private theorem spotH_admissible (s : Spot) : (spotH s : ℝ≥0∞) ≤ spot.optimalCost s :=
  le_iInf fun q => ENNReal.coe_le_coe.2 (spotH_le_cost q.1 q.2)

private theorem spot_cost_ge (s : Spot) (a : spot.Action s) : (1 : ℝ≥0) ≤ spot.stepCost s a := by
  change (1 : ℝ≥0) ≤ spotCost s a
  cases s <;> cases a <;> norm_num [spotCost]

-- The theorem identifies the traced answer: the optimal cost from `start` is `2`.
example : spot.optimalCost spot.initial = 2 := by
  obtain ⟨⟨sol, hsol, N, hN⟩, -⟩ := @aStarTree_optimal Spot spot _ spotEnum _ one_pos
    spot_cost_ge ⟨⟨directPlan, rfl⟩⟩ spotH spotH_admissible
  have h₁ := hN (N + 3) (by omega)
  change spotSearch spotH (N + 3) = _ at h₁
  rw [aStarTree_spotH] at h₁
  injection h₁ with h₂ h₃
  rw [← hsol, ← h₃]
  rfl

section

attribute [local instance] spotEnum

-- The nodes the search selects never score above the optimal cost.
example (F : Frontier spot)
    (hF : Relation.ReflTransGen
      (fun F F' => Frontier.advance spot (fun s _ g => g + spotH s) .tree F = .ok F')
      (Frontier.initial spot .tree) F) (i : ℕ) (n : Node spot)
    (hi : Frontier.select spot (fun s _ g => g + spotH s) F.openNodes = some i)
    (hn : F.openNodes[i]? = some n) :
    ((n.cost + spotH n.state : ℝ≥0) : ℝ≥0∞) ≤ spot.optimalCost spot.initial :=
  (aStarTree_optimal spot one_pos spot_cost_ge ⟨⟨directPlan, rfl⟩⟩ spotH
    spotH_admissible).2.1 F hF i n hi hn

end

end Cslib.Planning.DeterministicSearch.AStarTreeSearchTests
