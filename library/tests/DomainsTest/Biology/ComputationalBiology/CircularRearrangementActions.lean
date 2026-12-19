/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CircularRearrangementActions
import Mathlib.Tactic.NormNum

/-!
# Tests for the distinct inversion and transposition actions on a circular genome
-/

open Domains.Biology.ComputationalBiology.CircularRearrangementCuts
open Domains.Biology.ComputationalBiology.CircularRearrangementActions

/-! The number of cuts of an action is that of any of its rearrangements. -/

example : RearrangementAction.cutCount
    (actionOf (inversion (0 : ZMod 5) 2 (by norm_num))) = 2 := by
  rw [cutCount_actionOf]; decide

example : RearrangementAction.cutCount
    (actionOf (segPerm (0 : ZMod 5) 1 0 2 false false (by norm_num))) = 3 := by
  rw [cutCount_actionOf]; decide

example : RearrangementAction.cutCount (actionOf (1 : hyperoctahedral 5)) = 0 := by
  rw [cutCount_actionOf]; decide

/-! The columns `2` and `3` of the source's Table 5, `n = 2, …, 7`. -/

example : Nat.card {a : RearrangementAction 2 // a.cutCount = 2} = 1 :=
  (distinct_inversion_transposition_actions (n := 2)).2.2.2.2.2.1

example : Nat.card {a : RearrangementAction 2 // a.cutCount = 3} = 0 :=
  (distinct_inversion_transposition_actions (n := 2)).2.2.2.2.2.2.2

example : Nat.card {a : RearrangementAction 3 // a.cutCount = 2} = 1 :=
  (distinct_inversion_transposition_actions (n := 3)).2.2.2.2.2.1

example : Nat.card {a : RearrangementAction 3 // a.cutCount = 3} = 2 :=
  (distinct_inversion_transposition_actions (n := 3)).2.2.2.2.2.2.2

example : Nat.card {a : RearrangementAction 4 // a.cutCount = 2} = 2 :=
  (distinct_inversion_transposition_actions (n := 4)).2.2.2.2.2.1

example : Nat.card {a : RearrangementAction 4 // a.cutCount = 3} = 3 :=
  (distinct_inversion_transposition_actions (n := 4)).2.2.2.2.2.2.2

example : Nat.card {a : RearrangementAction 5 // a.cutCount = 2} = 2 :=
  (distinct_inversion_transposition_actions (n := 5)).2.2.2.2.2.1

example : Nat.card {a : RearrangementAction 5 // a.cutCount = 3} = 6 :=
  (distinct_inversion_transposition_actions (n := 5)).2.2.2.2.2.2.2

example : Nat.card {a : RearrangementAction 6 // a.cutCount = 2} = 3 :=
  (distinct_inversion_transposition_actions (n := 6)).2.2.2.2.2.1

example : Nat.card {a : RearrangementAction 6 // a.cutCount = 3} = 9 :=
  (distinct_inversion_transposition_actions (n := 6)).2.2.2.2.2.2.2

example : Nat.card {a : RearrangementAction 7 // a.cutCount = 2} = 3 :=
  (distinct_inversion_transposition_actions (n := 7)).2.2.2.2.2.1

example : Nat.card {a : RearrangementAction 7 // a.cutCount = 3} = 13 :=
  (distinct_inversion_transposition_actions (n := 7)).2.2.2.2.2.2.2

/-! A single region has no action with two or three cuts. -/

example : Nat.card {a : RearrangementAction 1 // a.cutCount = 2} = 0 :=
  (distinct_inversion_transposition_actions (n := 1)).2.2.2.2.2.1

example : Nat.card {a : RearrangementAction 1 // a.cutCount = 3} = 0 :=
  (distinct_inversion_transposition_actions (n := 1)).2.2.2.2.2.2.2
