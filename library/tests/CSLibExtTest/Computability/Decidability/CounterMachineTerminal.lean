/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.CounterMachineTerminal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace CounterMachineTerminalTest

open Cslib Cslib.CounterMachine

/-- A machine with two counters: from state `0` it increments counter `c₀` and moves to the
terminal state `1`, or tests counter `c₁` and stays in `0`. -/
def example2 : CounterMachine (Fin 2) 2 where
  init := 0
  terminal := {1}
  instr q := if q = 0 then {(.inc 0, 1), (.test 1, 0)} else ∅
  instr_nonempty q hq := by
    have : q = 0 := by
      fin_cases q
      · rfl
      · exact absurd rfl hq
    subst this
    simp
  instr_terminal q hq := by
    rw [Set.mem_singleton_iff] at hq
    subst hq
    rfl

/-- The initial state of the example is not terminal, and it has two instructions. -/
example : example2.init ∉ example2.terminal ∧ (example2.instr example2.init).card = 2 := by
  refine ⟨by simp [example2], by decide⟩

/-- The definition allows any number of counters; here is a machine with one counter whose only
state is terminal. -/
example : CounterMachine Unit 1 where
  init := ()
  terminal := Set.univ
  instr _ := ∅
  instr_nonempty _ h := absurd (Set.mem_univ _) h
  instr_terminal _ _ := rfl

/-- Terminal states have no instructions. -/
example {Q : Type} [Finite Q] {N : ℕ} (M : CounterMachine Q N) (q : Q) (hq : q ∈ M.terminal) :
    M.instr q = ∅ :=
  M.instr_terminal q hq

/-- Every state is terminal or has an instruction. -/
example {Q : Type} [Finite Q] {N : ℕ} (M : CounterMachine Q N) (q : Q) :
    q ∈ M.terminal ∨ (M.instr q).Nonempty := by
  by_cases hq : q ∈ M.terminal
  · exact Or.inl hq
  · exact Or.inr (M.instr_nonempty q hq)

/-- A configuration pairs a state with the contents of the counters. -/
example : Configuration (Fin 2) 2 := (0, ![3, 0])

/-- The three kinds of operations on a counter are distinct. -/
example : (Op.inc (0 : Fin 2)) ≠ Op.dec 0 ∧ (Op.dec (0 : Fin 2)) ≠ Op.test 0 := by
  decide

end CounterMachineTerminalTest
