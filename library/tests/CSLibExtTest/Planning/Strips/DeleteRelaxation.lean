/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.Strips.DeleteRelaxation

/-!
# Tests for the delete relaxation

The task has the atoms `false` and `true`, the initial state `{false}`, the goal `{true}` and one
operator that needs `false`, adds `true` and deletes `false`. It is in positive normal form, it has
the one-step plan from `{false}`, and from the empty state the goal is not relaxed reachable, so
there is no plan. No example assumes a hypothesis.
-/

@[expose] public section

open Cslib.Planning Cslib.Planning.Strips

namespace CSLibExtTest.Planning.Strips.DeleteRelaxation

/-- Needs `false`, adds `true`, deletes `false`. -/
def flipOp : Operator Bool := ⟨{false}, ∅, {true}, {false}⟩

/-- Initial state `{false}`, goal `{true}`, the one operator `flipOp`. -/
def flipTask : Strips.Task Bool := ⟨{false}, {true}, ∅, [flipOp]⟩

/-- The task is in positive normal form. -/
example : flipTask.PositiveNormalForm := ⟨rfl, by simp [flipTask, flipOp]⟩

/-- The operator is a plan from `{false}`. -/
example : flipTask.IsPlan {false} [flipOp] := by
  refine ⟨{true}, Strips.Task.Executes.cons (by simp [flipTask])
    ⟨by simp [flipOp], by simp [flipOp]⟩ ?_, by simp [Strips.Task.IsGoalState, flipTask]⟩
  have : flipOp.apply {false} = {true} := by decide
  rw [this]
  exact Strips.Task.Executes.nil

/-- From the empty state the goal is not relaxed reachable, so there is no plan. -/
example (plan : List (Operator Bool)) : ¬ flipTask.IsPlan ∅ plan := by
  intro h
  have hpnf : flipTask.PositiveNormalForm := ⟨rfl, by simp [flipTask, flipOp]⟩
  have hempty : flipTask.relaxedReachable ∅ = ∅ :=
    Finset.subset_empty.1 (Strips.Task.relaxedReachable_least le_rfl (by
      intro o ho hpre
      simp only [flipTask, List.mem_singleton] at ho
      subst ho
      simp [flipOp] at hpre))
  have := (flipTask.exists_isPlan_relax_iff hpnf ∅).1 ⟨_, flipTask.isPlan_relax_of_isPlan hpnf h⟩
  rw [hempty] at this
  simp [flipTask] at this

end CSLibExtTest.Planning.Strips.DeleteRelaxation
