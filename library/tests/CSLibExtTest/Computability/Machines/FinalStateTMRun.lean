/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.FinalStateTMRun

/-!
# Tests for Turing machines with final states

The tests build a machine with two states, the second one final, that moves right into the final
state from the start state, and show that it halts on its blank tape and that after one step its
run is at a configuration in the state `1`; they show that a machine without final states halts
on no tape, and that a machine whose start state is final halts on its blank tape and that its
initial configuration has no successor; and they evaluate one write on a tape and the two moves of
the head from the square `0`.
-/

namespace CSLibExtTest.Computability.Machines.FinalStateTMRun

open Cslib.Computability Cslib.Computability.FinalStateTM

/-- A machine with the states `0` and `1`, final state `1`, letters `false` (blank) and `true`,
which from the state `0` keeps the letter, moves right and enters the state `1`. -/
private def toFinal : FinalStateTM (Fin 2) Bool where
  start := 0
  final := {1}
  blank := false
  trans _ γ := (1, γ, .right)

/-- The blank tape of `toFinal`: the letter `false` on every square. -/
private def blankTape : toFinal.Tape where
  toFun _ := false
  finite_nonblank := by simp [toFinal]

/-- `toFinal` halts on its blank tape, and after one step its run is at a configuration in the
state `1`. -/
example : toFinal.Halts blankTape ∧ ∃ c, toFinal.run blankTape 1 = some c ∧ c.state = 1 := by
  have h0 : (toFinal.init blankTape).state ∉ toFinal.final := by
    rw [init_eq]
    simp [toFinal]
  have hrun : toFinal.run blankTape 1 = toFinal.step (toFinal.init blankTape) := by
    rw [run_succ, run_zero, Option.bind_some]
  rw [step_of_not_mem_final _ h0] at hrun
  exact ⟨(halts_iff blankTape).mpr ⟨1, _, hrun, by simp [toFinal]⟩, _, hrun, by simp [toFinal]⟩

/-- A machine with no final state halts on no tape. -/
example {Q Γ : Type*} (M : FinalStateTM Q Γ) (hM : M.final = ∅) (T : M.Tape) : ¬ M.Halts T := by
  intro h
  obtain ⟨_, c, _, hc⟩ := (halts_iff T).mp h
  simp [hM] at hc

/-- The machine `toFinal` started in its final state `1`. -/
private def startFinal : FinalStateTM (Fin 2) Bool := { toFinal with start := 1 }

/-- The blank tape of `startFinal`: the letter `false` on every square. -/
private def startFinalTape : startFinal.Tape where
  toFun _ := false
  finite_nonblank := by simp [startFinal, toFinal]

/-- `startFinal`, whose start state `1` is final, halts on its blank tape, and its initial
configuration has no successor. -/
example :
    startFinal.Halts startFinalTape ∧ startFinal.step (startFinal.init startFinalTape) = none :=
  halts_of_start_mem_final (by simp [startFinal, toFinal]) _

/-- Writing the letter `true` on the square `0` of the blank tape of `toFinal` puts `true` on
that square. -/
example : (blankTape.write 0 true).toFun 0 = true := by
  rw [Tape.write_toFun, Function.update_self]

/-- A move of the head to the left from the square `0` leads to the square `-1`, and a move to
the right leads to the square `1`. -/
example : moveHead .left 0 = -1 ∧ moveHead .right 0 = 1 := by
  rw [moveHead_left, moveHead_right]
  decide

end CSLibExtTest.Computability.Machines.FinalStateTMRun
