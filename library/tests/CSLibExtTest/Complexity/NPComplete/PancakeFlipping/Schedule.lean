/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Schedule

/-!
# Testing receiver effects and nested calls

The inner switch begins just after the first 57 positions. A closed test
fails, and a key followed by its test consumes the entire receiver.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : (Triple.mk 0 [] [] []).device.stop = delay 0 ++ delay 57 := rfl

example (s x : List ℕ) (hx : x ≠ []) :
    ¬ Wins ([7] ++ x ++ (latch 0 ++ s)) := by
  simpa [lamp] using (reads_test 0 false s).apply x hx

example (s : List ℕ) : Reads [10, 7] (latch 0 ++ s) (segment 0 12 ++ s) True := by
  have h : Reads [7] (unlocked 0 ++ s) (segment 0 12 ++ s) True := by
    simpa [lamp] using reads_test 0 true s
  exact (reads_key 0 s).then_do h
