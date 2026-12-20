/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OneTapeMachine.VerdictRerouting
meta import CSLibExt.Computability.OneTapeMachine.VerdictRerouting

open CSLibExt.Computability.OneTapeMachine

namespace CSLibExtTest.Computability.OneTapeMachine.VerdictRerouting

-- Erase the first cell and move right. At the second cell, accept on false, reject on true,
-- and keep walking right on blanks. State 3 is live; it cannot double as the reject sink.
private def scan : Machine where
  extraStates := 1
  extraSymbols := 0
  transition q x :=
    if q = 0 then (3, 0, .right)
    else if x = 0 then (3, 0, .right)
    else (if x = 1 then 1 else 2, 1, .left)

-- Observe the physical configuration, not an output label supplied by a wrapper.
private def observe (M : Machine) (w : List Bool) (t : ℕ) : ℕ × ℤ × ℕ × ℕ :=
  let c := run M w t
  (c.state.val, c.head, (c.tape 0).val, (c.tape 1).val)

#guard observe scan.swapVerdicts [true, false] 1 == (3, 1, 0, 1)
#guard observe scan.swapVerdicts [true, false] 2 == (2, 0, 0, 1)
#guard observe scan.swapVerdicts [false, true] 5 == (1, 0, 0, 1)
#guard observe scan.silenceRejection [true, false] 2 == (1, 0, 0, 1)
#guard observe scan.silenceRejection [false, true] 2 == (4, 0, 0, 1)
#guard observe scan.silenceRejection [false, true] 7 == (4, 0, 0, 1)
#guard observe scan.acceptOnHalt [false, true] 2 == (1, 0, 0, 1)
#guard observe scan.acceptOnHalt [true, false] 2 == (1, 0, 0, 1)
#guard observe scan.acceptOnHalt [] 7 == (3, 7, 0, 0)

-- On the original rejection, the nonhalting claim holds at *every* time, not just time 7.
example : ∀ t, ¬ Halted (run scan.silenceRejection [false, true] t) := by
  change [false, true] ∈ scan.silenceRejection.divergingLanguage
  rw [scan.silenceRejection_languages.2.2, Language.mem_add]
  exact Or.inl ⟨2, by decide⟩

end CSLibExtTest.Computability.OneTapeMachine.VerdictRerouting
