/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.ProjectNetwork.StartWindows
import Mathlib.Data.Fin.VecNotation

/-! # Checks for project schedules with integer start windows -/

namespace CSLibExtTest.Scheduling.ProjectNetwork

open Cslib.Scheduling.ProjectNetwork

private def pair (ordered : Prop) : WindowedProject (Fin 2) Unit where
  precedence := ⟨fun i j ↦ ordered ∧ i = 0 ∧ j = 1⟩
  duration _ := 1
  duration_pos _ := by decide
  earliest _ := 0
  latest _ := 1
  window _ := by decide
  capacity _ := 1
  demand _ _ := 1

/-- A successor can start at its predecessor's completion and use the same resource. -/
example : (pair True).Feasible ![0, 1] := by
  rw [WindowedProject.feasible_iff]
  refine ⟨by decide, ?_, by decide⟩
  rintro i j ⟨_, rfl, rfl⟩
  decide

/-- With no precedence constraint the two simultaneous jobs still overload the resource. -/
example : ¬(pair False).Feasible ![0, 0] := by
  intro h
  exact (by decide : ¬(∑ j ∈ activeJobs (pair False).duration ![0, 0] 0,
    (pair False).demand j ()) ≤ (pair False).capacity ()) (h.2.2 () 0 le_rfl)

/-- Conversion to natural ticks must not turn a negative start into an allowed one. -/
example : ¬(pair True).Feasible ![-1, 1] := by
  rw [WindowedProject.feasible_iff]
  exact fun h ↦ (by decide : ¬(0 : ℤ) ≤ -1) (h.1 0).1

private def single : WindowedProject Unit Empty where
  precedence := ⟨fun _ _ ↦ False⟩
  duration _ := 2
  duration_pos _ := by decide
  earliest _ := 3
  latest _ := 3
  window _ := by decide
  capacity := Empty.elim
  demand _ := Empty.elim

/-- A singleton window and an empty resource set are both allowed. -/
example : single.Feasible (fun _ ↦ 3) :=
  ⟨by decide, fun _ _ h ↦ False.elim h, fun r ↦ r.elim⟩

/-- The two-period job starts at 3 and has already left at 5. -/
example : () ∈ activeJobs single.duration (fun _ ↦ 3) 3 ∧
    () ∉ activeJobs single.duration (fun _ ↦ 3) 5 :=
  single.activeJobs_endpoints (fun _ ↦ 3) ()

end CSLibExtTest.Scheduling.ProjectNetwork
