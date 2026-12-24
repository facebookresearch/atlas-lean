/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.PartialCorrectnessCharacterizations

/-!
# Tests for partial-correctness characterizations

These examples exercise all four conjuncts of `Cslib.IMP.valid_iff_sp_wlp`.
The command increments variable `0` from `4` to `5` and preserves variable `1`
at `7`. A terminating witness also refutes the incorrect postcondition `6`.

## Main results

The examples derive image entailment, validity, weakest-liberal-precondition
entailment, validity of the image itself, and entailment of another valid
postcondition. Private fixtures are
`CSLibExtTest.ComputerScience.PartialCorrectnessCharacterizations.increment`,
`CSLibExtTest.ComputerScience.PartialCorrectnessCharacterizations.pre`,
`CSLibExtTest.ComputerScience.PartialCorrectnessCharacterizations.post`,
`CSLibExtTest.ComputerScience.PartialCorrectnessCharacterizations.sp`, and
`CSLibExtTest.ComputerScience.PartialCorrectnessCharacterizations.increment_valid`.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.PartialCorrectnessCharacterizations

open Cslib.IMP

private def increment : Cmd :=
  .assign 0 (.add (.var 0) (.const 1))

private def pre : Assertion :=
  fun s => s 0 = 4 ∧ s 1 = 7

private def post : Assertion :=
  fun s => s 0 = 5 ∧ s 1 = 7

private def sp : Assertion :=
  fun t => t ∈ SetRel.image
    {pair : State × State | Denote increment pair.1 pair.2} {s | pre s}

private theorem increment_valid : Valid pre increment post := by
  intro initial final hpre hstep
  obtain ⟨hzero, hone⟩ := hpre
  rw [increment, BigStep.assign_iff] at hstep
  subst final
  simp [post, AExp.eval, Function.update, hzero, hone]

example : sp.Entails post := by
  exact (valid_iff_sp_wlp increment pre post).1.mpr increment_valid

example : Valid pre increment post := by
  exact (valid_iff_sp_wlp increment pre post).1.mp
    ((valid_iff_sp_wlp increment pre post).1.mpr increment_valid)

example : pre.Entails (wlp increment post) := by
  exact (valid_iff_sp_wlp increment pre post).2.1.mp increment_valid

example : Valid pre increment post := by
  exact (valid_iff_sp_wlp increment pre post).2.1.mpr
    ((valid_iff_sp_wlp increment pre post).2.1.mp increment_valid)

example : Valid pre increment sp := by
  exact (valid_iff_sp_wlp increment pre post).2.2.1

example : sp.Entails (fun s => s 1 = 7) := by
  apply (valid_iff_sp_wlp increment pre post).2.2.2
  intro initial final hpre hstep
  exact (increment_valid hpre hstep).2

example : ¬sp.Entails (fun s => s 0 = 6) := by
  intro hentails
  let initial : State := fun n => if n = 0 then 4 else 7
  have hpre : pre initial := by
    simp [pre, initial]
  have hstep : BigStep increment initial
      (Function.update initial 0 ((AExp.add (.var 0) (.const 1)).eval initial)) :=
    BigStep.assign initial 0 (.add (.var 0) (.const 1))
  have hfinal := (valid_iff_sp_wlp increment pre post).2.2.1 hpre hstep
  have hwrong := hentails hfinal
  simp [AExp.eval, initial, Function.update] at hwrong

end CSLibExtTest.ComputerScience.PartialCorrectnessCharacterizations

end
