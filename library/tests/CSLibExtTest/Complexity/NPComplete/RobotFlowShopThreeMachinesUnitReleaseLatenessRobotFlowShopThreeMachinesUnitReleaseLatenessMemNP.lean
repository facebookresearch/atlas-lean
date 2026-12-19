/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLatenessRobotFlowShopThreeMachinesUnitReleaseLatenessMemNP
import Mathlib.Tactic.FinCases

/-! # Tests for robot flow shop NP membership -/

open MetaMathlibExt.BitstringEncoding

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLateness

private def feasibleInstance : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance :=
  ([(2, 0, 1, 7), (1, 2, 2, 12)], (0, 1))

private theorem feasible_example : RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible
    feasibleInstance := by
  refine ⟨fun j => if j.val = 0 then 1 else 2, fun j => if j.val = 0 then 2 else 4,
    fun j => if j.val = 0 then 4 else 5, fun j => if j.val = 0 then 5 else 6,
    fun j => if j.val = 0 then 5 else 8, ?_⟩
  constructor
  · unfold RobotFlowShopThreeMachinesWeightedTardiness.IsRobotSchedule
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> decide
    · intro j k
      fin_cases j <;> fin_cases k <;> decide
    · intro j k
      fin_cases j <;> fin_cases k <;> decide
    · intro j k
      fin_cases j <;> fin_cases k <;> decide
    · intro j k
      fin_cases j <;> fin_cases k <;> decide
    · intro j k
      fin_cases j <;> fin_cases k <;> decide
    · intro j k
      fin_cases j <;> fin_cases k <;> decide
  · constructor <;> intro j <;> fin_cases j <;> decide

private def infeasibleInstance : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance :=
  (feasibleInstance.1, (0, 2))

private theorem infeasible_example :
    ¬RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible infeasibleInstance := by
  rintro ⟨a, b, c, e, f, h, hr, hl⟩
  let j : Job infeasibleInstance := ⟨0, by decide⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.1 j
  have hrj := hr j
  have hlj := hl j
  change 1 ≤ a j at hrj
  change f j + 1 + 2 ≤ 7 + 0 at hlj
  change b j + 2 ≤ c j at h₂
  change e j + 0 ≤ f j at h₄
  omega

private def emptyInstance : RobotFlowShopThreeMachinesUnitReleaseLatenessInstance := ([], (0, 0))

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode feasibleInstance).length ∧
      R (bitEncode feasibleInstance, w)) ∧
    (∀ w, w.length ≤ p.eval 0 → R ([], w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode emptyInstance).length →
      R (bitEncode emptyInstance, w) = false) ∧
    (∀ w, w.length ≤ p.eval (bitEncode infeasibleInstance).length →
      R (bitEncode infeasibleInstance, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := robotFlowShopThreeMachinesUnitReleaseLateness_mem_NP
  have accept : robotFlowShopThreeMachinesUnitReleaseLatenessDec (bitEncode feasibleInstance) := by
    have hw : WellFormed feasibleInstance := by simp [WellFormed, feasibleInstance]
    simp [robotFlowShopThreeMachinesUnitReleaseLatenessDec, hw, feasible_example]
  have reject (x : List Bool) (hx : robotFlowShopThreeMachinesUnitReleaseLatenessDec x = false)
      (w : List Bool) (hw : w.length ≤ p.eval x.length) : R (x, w) = false := by
    apply Bool.eq_false_iff.mpr
    intro hr
    exact Bool.noConfusion (hx.symm.trans ((h x).mpr ⟨w, hw, hr⟩))
  refine ⟨p, R, hR, (h _).mp accept, reject [] rfl, reject _ ?_, reject _ ?_⟩
  · simp [robotFlowShopThreeMachinesUnitReleaseLatenessDec, emptyInstance, WellFormed]
  · simp [robotFlowShopThreeMachinesUnitReleaseLatenessDec, infeasible_example]

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLateness
