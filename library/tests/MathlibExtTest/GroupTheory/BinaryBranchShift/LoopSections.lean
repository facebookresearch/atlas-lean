/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.LoopSections

/-! The sections above a single loop labelled by a root swap are trivial. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter Diagram

private def swapLoop : Diagram Unit Unit := ⟨id, id, fun _ => a⟩

example : swapLoop.Active := by
  rintro ⟨f, hf⟩
  have h := hf ()
  simp [mark, swapLoop, Letter.bit] at h

example : child (swapLoop.loops ()) true = ⊥ := by
  rw [← loops_lift]
  have he {u v : Unit × Bool} {w : List Letter} (h : swapLoop.lift.Read u w v) :
      eval w = 1 := by
    induction h with
    | nil => rfl
    | cons hs _ ih =>
      cases hs <;> simp [swapLoop, lift, part, ih]
  apply bot_unique
  rintro _ ⟨w, hw, rfl⟩
  exact he hw

example : Tame (child ⊤ false) := by rw [child_top]; exact .top
