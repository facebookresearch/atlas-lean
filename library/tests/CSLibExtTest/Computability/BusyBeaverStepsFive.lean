/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.BusyBeaverStepsFive

/-!
# Five-state Busy Beaver runtime tests

The 47,176,870-step cutoff decides blank-tape halting, and a machine still running after one step
less can halt on the next step.
-/

open Cslib.BusyBeaver Cslib.BusyBeaverWanted

example (M : Machine 5) : Halts M ↔ HaltsWithin M 47176870 := by
  refine ⟨fun h => haltsWithin_mono (haltsWithin_haltTime M h) ?_, fun h => ⟨47176870, h⟩⟩
  simpa only [busyBeaverSteps_five_wanted] using haltTime_le_busyBeaverSteps M h

example : ∃ M : Machine 5, ¬ HaltsWithin M 47176869 ∧ HaltsWithin M 47176870 := by
  obtain ⟨M, hM⟩ := exists_stepsOf_eq 5
  rw [busyBeaverSteps_five_wanted] at hM
  by_cases h : Halts M
  · simp only [stepsOf, dite_eq_left h] at hM
    refine ⟨M, fun h' => ?_, hM ▸ haltsWithin_haltTime M h⟩
    have := haltTime_le M h h'
    omega
  · simp [stepsOf, h] at hM
