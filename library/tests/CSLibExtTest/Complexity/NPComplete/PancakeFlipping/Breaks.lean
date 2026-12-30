/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Breaks

/-!
# Breakpoint counts and full-length flips

A full reversal may remove the final breakpoint. A flip of length one leaves it in place.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : budget [2, 1] = 1 := by decide

example : budget [1, 2, 3] = 0 := by decide

example : Wins [2, 1, 3] := by
  apply (feasible_budget [2, 1]).mp
  exact ⟨[2], by decide, by simp, rfl⟩

example : gaps (MetaMathlibExt.Complexity.NPComplete.PancakeFlipping.flip 1 [2, 1, 3]) = 1 :=
  by decide

example : ([3, 2, 1] : List ℕ).Perm [1, 2, 3] := run_perm [1, 2, 3] [5]

example : ([2] : List ℕ).foldl
    (fun x r => MetaMathlibExt.Complexity.NPComplete.PancakeFlipping.flip r x)
    ([1, 2] ++ [3]) = [2, 1] ++ [3] :=
  run_append [1, 2] [3] [2] (by simp)

example : bad 0 1 = 0 ∧ bad 1 0 = 0 ∧ bad 1 1 = 1 := by
  simp [bad_eq, near]
