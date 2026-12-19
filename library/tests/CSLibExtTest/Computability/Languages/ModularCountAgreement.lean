/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.ModularCountAgreement

/-! # The six-state specialization and boundary cases -/

open Cslib.Language

example : [] ∉ oppositeCountResidues 2 3 := by
  change ¬ (2 ∣ 0 ↔ ¬ 3 ∣ 0); decide

example : [true, false, true, false] ∈ oppositeCountResidues 2 3 := by
  change 2 ∣ 2 ↔ ¬ 3 ∣ 2; decide

example : [true, true, true] ∉ (oppositeCountDFA 2 3).accepts := by
  rw [oppositeCountDFA_accepts]
  change ¬ (2 ∣ 0 ↔ ¬ 3 ∣ 3); decide

example {Q : Type} [Fintype Q] (D : DFA Bool Q)
    (h : D.accepts = oppositeCountResidues 2 3) : 6 ≤ Fintype.card Q :=
  (oppositeCount_minimum 2 3 (by decide)).2 D h

-- Modulus one in the first coordinate does not require an extra state.
example {Q : Type} [Fintype Q] (D : DFA Bool Q)
    (h : D.accepts = oppositeCountResidues 1 5) : 5 ≤ Fintype.card Q :=
  (oppositeCount_minimum 1 5 (by decide)).2 D h

example : [false, false, true] ∈ oppositeCountResidues 2 2 := by
  rw [mem_oppositeCount_two_two]; decide

example : [false, true] ∉ oppositeCountResidues 2 2 := by
  rw [mem_oppositeCount_two_two]; decide
