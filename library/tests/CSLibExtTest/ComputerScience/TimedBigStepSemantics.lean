/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.TimedBigStepSemantics

/-!
# Tests for least rule-closed timed big-step semantics

These examples use both parts of `Cslib.TimedIMP.BigStep.least_rule_closed` to derive concrete
executions in any rule-closed relation. They cover all seven rules, a signed assignment, unequal
conditional branch costs, and a state-changing loop with two iterations and a final false test.
`CSLibExtTest.ComputerScience.TimedBigStepSemantics.state` initializes `"x"` and sets other
variables to `-7`. `CSLibExtTest.ComputerScience.TimedBigStepSemantics.advance` increments
`"x"` by two, and
`CSLibExtTest.ComputerScience.TimedBigStepSemantics.belowFour` compares `"x"` with four.

## Main results

* Concrete instances of `Cslib.TimedIMP.BigStep.least_rule_closed` for all seven execution rules.

## References

M. P. L. Haslbeck and T. Nipkow, "Hoare logics for time bounds: a study in meta theory",
TACAS 2018, Section 2, <https://doi.org/10.1007/978-3-319-89960-2_9>; "Hoare Logics for Time
Bounds", Archive of Formal Proofs, 2018, theory document of February 6, 2026, Sections 1.1,
1.2, 2 and 3.1 (`big_step_t`), <https://www.isa-afp.org/entries/Hoare_Time.html>.
-/

namespace CSLibExtTest.ComputerScience.TimedBigStepSemantics

open Cslib.TimedIMP
open Cslib.TimedIMP.BigStep

private def state (n : Int) : String → Int := Function.update (fun _ => -7) "x" n

private def advance : Cmd := .assign "x" (.add (.var "x") (.const 2))

private def belowFour : BExp := .lt (.var "x") (.const 4)

example (Q : Cmd → (String → Int) → Nat → (String → Int) → Prop) (hQ : RulesClosed Q) :
    Q .skip (state 3) 1 (state 3) := by
  apply least_rule_closed.2 Q hQ
  exact least_rule_closed.1.skip (state 3)

example (Q : Cmd → (String → Int) → Nat → (String → Int) → Prop) (hQ : RulesClosed Q) :
    Q (.assign "x" (.div (.const (-3)) (.const 2))) (state 5) 1 (state (-2)) := by
  apply least_rule_closed.2 Q hQ
  simpa [state, Function.update_idem] using
    least_rule_closed.1.assign (state 5) "x" (.div (.const (-3)) (.const 2))

example (Q : Cmd → (String → Int) → Nat → (String → Int) → Prop) (hQ : RulesClosed Q) :
    Q (.seq advance advance) (state 0) 2 (state 4) := by
  apply least_rule_closed.2 Q hQ
  have first : BigStep advance (state 0) 1 (state 2) := by
    simpa [advance, state, Function.update_idem] using
      least_rule_closed.1.assign (state 0) "x" (.add (.var "x") (.const 2))
  have second : BigStep advance (state 2) 1 (state 4) := by
    simpa [advance, state, Function.update_idem] using
      least_rule_closed.1.assign (state 2) "x" (.add (.var "x") (.const 2))
  exact least_rule_closed.1.seq advance advance (state 0) (state 2) (state 4) 1 1 first second

example (Q : Cmd → (String → Int) → Nat → (String → Int) → Prop) (hQ : RulesClosed Q) :
    Q (.ite belowFour advance (.seq advance advance)) (state 0) 2 (state 2) := by
  apply least_rule_closed.2 Q hQ
  apply least_rule_closed.1.iteTrue belowFour advance (.seq advance advance) (state 0) (state 2) 1
  · simp [belowFour, state]
  · simpa [advance, state, Function.update_idem] using
      least_rule_closed.1.assign (state 0) "x" (.add (.var "x") (.const 2))

example (Q : Cmd → (String → Int) → Nat → (String → Int) → Prop) (hQ : RulesClosed Q) :
    Q (.ite belowFour advance (.seq advance advance)) (state 4) 3 (state 8) := by
  apply least_rule_closed.2 Q hQ
  apply least_rule_closed.1.iteFalse belowFour advance (.seq advance advance) (state 4) (state 8) 2
  · simp [belowFour, state]
  · have first : BigStep advance (state 4) 1 (state 6) := by
      simpa [advance, state, Function.update_idem] using
        least_rule_closed.1.assign (state 4) "x" (.add (.var "x") (.const 2))
    have second : BigStep advance (state 6) 1 (state 8) := by
      simpa [advance, state, Function.update_idem] using
        least_rule_closed.1.assign (state 6) "x" (.add (.var "x") (.const 2))
    exact least_rule_closed.1.seq advance advance (state 4) (state 6) (state 8) 1 1 first second

example (Q : Cmd → (String → Int) → Nat → (String → Int) → Prop) (hQ : RulesClosed Q) :
    Q (.while belowFour advance) (state 5) 1 (state 5) := by
  apply least_rule_closed.2 Q hQ
  exact least_rule_closed.1.whileFalse belowFour advance (state 5) (by simp [belowFour, state])

example (Q : Cmd → (String → Int) → Nat → (String → Int) → Prop) (hQ : RulesClosed Q) :
    Q (.while belowFour advance) (state 0) 5 (state 4) := by
  apply least_rule_closed.2 Q hQ
  have first : BigStep advance (state 0) 1 (state 2) := by
    simpa [advance, state, Function.update_idem] using
      least_rule_closed.1.assign (state 0) "x" (.add (.var "x") (.const 2))
  have second : BigStep advance (state 2) 1 (state 4) := by
    simpa [advance, state, Function.update_idem] using
      least_rule_closed.1.assign (state 2) "x" (.add (.var "x") (.const 2))
  have stop : BigStep (.while belowFour advance) (state 4) 1 (state 4) :=
    least_rule_closed.1.whileFalse belowFour advance (state 4) (by simp [belowFour, state])
  have rest : BigStep (.while belowFour advance) (state 2) 3 (state 4) :=
    least_rule_closed.1.whileTrue belowFour advance (state 2) (state 4) (state 4) 1 1
      (by simp [belowFour, state]) second stop
  exact least_rule_closed.1.whileTrue belowFour advance (state 0) (state 2) (state 4) 1 3
    (by simp [belowFour, state]) first rest

end CSLibExtTest.ComputerScience.TimedBigStepSemantics
