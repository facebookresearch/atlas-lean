/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.RecompressionInterpretation

open Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted

private def rules : List (List (Letter Bool)) :=
  [[.inl false, .inl true], [.inr 0, .inr 0], [.inr 1, .inl true]]

example : Decode rules [.inr 2, .inr 0] =
    [false, true, false, true, true, false, true] := by decide

example : Earlier (α := Bool) 1 (.inr 0) := Nat.zero_lt_one

example : ¬ Earlier (α := Bool) 1 (.inr 1) := Nat.lt_irrefl 1

example (s : State Bool Unit) (hs : Valid s) :
    Valid (Round ∅ ∅ s) := (round_effect s ∅ ∅ hs (by simp) (by simp)).1
