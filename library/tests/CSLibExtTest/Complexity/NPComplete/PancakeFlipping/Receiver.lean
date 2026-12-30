/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Receiver

/-!
# Receiver and delay guards

Check the two directions of an actual delay and the trap at the end of an empty payload.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example (s : List ℕ) : ¬ Wins ((wrap 0 []).reverse ++ [] ++ ([] ++ latch 0 ++ s)) :=
  wrap_trap 0 [] [] [] s

example : (delay 0).reverse = [52, 6, 40, 55, 43] := by decide

example (u s : List ℕ) :
    let c : Spans := ⟨0, delay 0, [19], [31], by decide, by decide, by decide, by decide⟩
    c.Shield (u ++ latch 33 ++ latch 45 ++ s) := by
  intro c
  exact delay_shield c (Or.inl ⟨[], [], by simp [c]⟩) u s
