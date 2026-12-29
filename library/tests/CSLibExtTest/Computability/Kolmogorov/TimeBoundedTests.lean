/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.TimeBounded
public import CSLibExt.Computability.Machines.Turing.MultiTape.Code

public section

/-!
# Tests for time-bounded Kolmogorov complexity

With time bound zero no program qualifies, for every machine. The machine of the empty code halts
after one step without output: relative to it the empty string has complexity zero under the time
bound one, under Levin's complexity, without a time bound and conditionally, while the time bound
zero gives infinity.
-/

set_option autoImplicit false

open Cslib.Kolmogorov
open Cslib.Turing.MultiTapeTM (Code)

namespace CSLibExtTest.Computability.Kolmogorov.TimeBounded

/-- With time bound zero no program qualifies: a run starts in a state that is not halted. -/
example {k : ℕ} {State : Type*} (U : Turing.MultiTapeTM k Bool State) (x : List Bool) :
    timeBoundedK U (fun _ ↦ 0) x = ⊤ := by
  simp only [timeBoundedK_eq, iInf_eq_top]
  intro p hp
  exact absurd (computes_and_runsInTime_iff.1 hp).1 (by simp [Turing.MultiTapeTM.runFrom])

/-- The empty code: every key is missing, so its machine halts after one step without output. -/
def haltCode : Code 0 := ⟨[]⟩

/-- On every input, the machine of the empty code halts with the empty output within one step. -/
theorem haltCode_computes (w : List Bool) :
    haltCode.toTM.Computes w [] ∧ haltCode.toTM.RunsInTime w 1 :=
  computes_and_runsInTime_iff.2 ((Code.evalSteps_eq_some_iff haltCode w 1 []).1 (by
    cases w <;> rfl))

example : timeBoundedK haltCode.toTM (fun _ ↦ 1) [] = 0 := by
  rw [timeBoundedK_eq]
  exact nonpos_iff_eq_zero.1 (iInf₂_le [] (haltCode_computes []))

example : timeBoundedK haltCode.toTM (fun _ ↦ 0) [] = ⊤ := by
  simp only [timeBoundedK_eq, iInf_eq_top]
  intro p hp
  exact absurd (computes_and_runsInTime_iff.1 hp).1 (by simp [Turing.MultiTapeTM.runFrom])

example : machineK haltCode.toTM [] = 0 := by
  rw [machineK_eq]
  refine nonpos_iff_eq_zero.1 ((iInf_le _ []).trans ((iInf_le _ (haltCode_computes []).1).trans ?_))
  simp

example : levinKt haltCode.toTM [] = 0 := by
  rw [levinKt_eq]
  refine nonpos_iff_eq_zero.1 ((iInf_le _ []).trans ((iInf_le _ 1).trans
    ((iInf_le _ le_rfl).trans ((iInf_le _ (haltCode_computes [])).trans ?_))))
  simp

/-- The machine ignores its input, so the auxiliary input `[true]` changes nothing. -/
example : timeBoundedKGiven haltCode.toTM (fun _ ↦ 1) [] [true] = 0 := by
  rw [timeBoundedKGiven_eq]
  exact nonpos_iff_eq_zero.1 (iInf₂_le [] (haltCode_computes (pairDescribe [true] [])))

end CSLibExtTest.Computability.Kolmogorov.TimeBounded
