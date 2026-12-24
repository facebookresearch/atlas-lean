/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ThreeStateReturnExpression

/-! # Tests of the three-state language equations -/

namespace CSLibExtTest.ThreeStateReturnExpression

open ThreeStateReturn

-- One return through the waiting state, with two intervening b's, then the final b.
example : [true,false,true,true,false,true] ∈ machine.accepts := by
  rw [residual_solution.1, ← RegularExpression.rmatch_iff_matches']
  decide

-- Removing its final b reaches the initial state, not the accepting state.
example : [true,false,true,true,false] ∉ machine.accepts := by
  rw [residual_solution.1, ← RegularExpression.rmatch_iff_matches']
  decide

-- The one-letter suffix b distinguishes the initial state from the waiting state.
example : machine.evalFrom 0 [true] = 2 ∧ machine.evalFrom 1 [true] = 1 := by decide

-- The empty input is accepted only by state two.
example : ∀ q : Fin 3, [] ∈ machine.acceptsFrom q ↔ q = 2 := by intro q; rfl

end CSLibExtTest.ThreeStateReturnExpression
