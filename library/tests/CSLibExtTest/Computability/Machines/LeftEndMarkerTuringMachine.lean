/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.LeftEndMarkerTuringMachine
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! Examples and checks for `CSLibExt.Computability.Machines.LeftEndMarkerTuringMachine`. -/

namespace CSLibExtTest.Computability.Machines.LeftEndMarkerTuringMachine

open Cslib.Computability.Machines

/-- The transition function of `stepRight`: in state `0`, reading the marker `0` it writes the
marker, stays in state `0` and moves right, and reading the blank `1` it writes the blank, enters
the accepting state `1` and moves right; it is undefined in the states `1` and `2`. -/
private def stepRightTransition : Fin 3 → Fin 2 → Option (Fin 3 × Fin 2 × Turing.Dir)
  | 0, 0 => some (0, 0, Turing.Dir.right)
  | 0, 1 => some (1, 1, Turing.Dir.right)
  | _, _ => none

/-- A machine with states `Fin 3` (initial `0`, accepting `1`, rejecting `2`) and tape alphabet
`Fin 2` (marker `0`, blank `1`) that steps off the marker and accepts at the first blank: the
structure's three conditions hold for `stepRightTransition`. -/
private def stepRight : LeftEndMarkerTuringMachine (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  marker := 0
  blank := 1
  transition := stepRightTransition
  transition_accept := by decide
  transition_reject := by decide
  transition_marker := by
    intro q r b d h
    fin_cases q <;> simp_all [stepRightTransition]

/-- In `stepRight`, the halting states are exactly the accepting state `1` and the rejecting
state `2`. -/
example (q : Fin 3) : q ∈ stepRight.halting ↔ q = 1 ∨ q = 2 :=
  stepRight.mem_halting_iff q

/-- In `stepRight`, the transition function is undefined in the rejecting state `2` on the
marker `0`. -/
example : stepRight.transition 2 0 = none :=
  stepRight.transition_eq_none_of_mem_halting ((stepRight.mem_halting_iff 2).mpr (Or.inr rfl)) 0

/-- In `stepRight`, the transition from the initial state `0` on the blank `1` writes the blank,
enters the accepting state `1` and moves right. -/
example : stepRight.transition stepRight.start stepRight.blank =
    some (stepRight.accept, stepRight.blank, Turing.Dir.right) :=
  rfl

end CSLibExtTest.Computability.Machines.LeftEndMarkerTuringMachine
