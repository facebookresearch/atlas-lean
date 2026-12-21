/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OneTapeMachine.GrowingRunPrinter
meta import CSLibExt.Computability.OneTapeMachine.GrowingRunPrinter

open CSLibExt.Computability.OneTapeMachine

example : growingRunPrefix 3 = [false, true, false, true, true, false, true, true, true] := rfl

private def window (t n : ℕ) : List ℕ :=
  (List.range n).map fun i => ((run growingRunPrinter [] t).tape (i : ℤ)).val

-- At step 36 the third block has not started. Its cells change during the next sweep,
-- while the first five symbols keep their literal values at every intermediate step.
#guard window 36 8 == [1, 2, 1, 2, 2, 4, 3, 3]
#guard (List.range 41).all fun j => window (36 + j) 5 == [1, 2, 1, 2, 2]
#guard window 76 10 == [1, 2, 1, 2, 2, 1, 2, 2, 2, 4]

-- Every finite window is covered by one of the stabilized prefixes.
example (k : ℕ) : k ≤ (growingRunPrefix k).length := by
  cases k <;> simp [growingRunPrefix]
  omega

example : ∃ T, ∀ t ≥ T,
    (run growingRunPrinter [] t).tape 5 = inputSymbol growingRunPrinter false := by
  obtain ⟨T, h⟩ := growingRunPrinter_stabilizes 3
  exact ⟨T, fun t ht => h t ht ⟨5, by decide⟩⟩
