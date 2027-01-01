/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.InactiveSheets

/-! A directed loop read on its two different sheets. -/

open MathlibExt.GroupTheory.BinaryBranchShift Letter Diagram

private def bLoop : Diagram Unit Unit := ⟨id, id, fun _ => b⟩

example : ¬ bLoop.Active := fun h => h ⟨fun _ => false, fun _ => rfl⟩
example : (bLoop.layer (fun _ => false)).lab () = a := rfl
example : (bLoop.layer (fun _ => true)).lab () = c := rfl

example : ∃ x, x ≠ a ∧ eval [b, d, c, idle] = gen x := by
  obtain ⟨x, hx, he, _⟩ := directed_word (w := [b, d, c, idle]) (by simp)
  exact ⟨x, hx, he⟩
