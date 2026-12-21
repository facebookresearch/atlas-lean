/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.LastOneEvenSuffix

/-! # Trailing zeros are counted after a one, not from the start -/

namespace CSLibExtTest.LastOneEvenSuffix

open LastOneParity

example : machine.eval [] = none ∧ machine.eval [false,false] = none := by decide

-- A later one discards the earlier odd zero run. Two trailing zeros then restore acceptance.
example : machine.eval [true,false,true,false,false] = some true ∧
    machine.eval [true,false,true,false] = some false := by decide

-- Testing a prior odd state distinguishes a reset from two toggles, despite those words
-- having the same action from a prior even state.
example : machine.evalFrom (some false) [true] = some true ∧
    machine.evalFrom (some false) [false,false] = some false := by decide

example (w : List Bool) : w ++ [true,false,false,false,false] ∈ machine.accepts :=
  (accepts_iff _).mpr ⟨w,2,rfl⟩

end CSLibExtTest.LastOneEvenSuffix
