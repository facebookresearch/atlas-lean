/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Join

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Plan

-- Both joins at the northwest patch are present on this array.
private def square : Plan := ⟨2, 2, [], by decide, by decide⟩

example : (east 0 0).compatible (south 0 0) := by
  let x : square.Edge := ⟨east 0 0, .inr ⟨0, 0, by decide, by decide, .inl ⟨by decide, rfl⟩⟩⟩
  let y : square.Edge := ⟨south 0 0, .inr ⟨0, 0, by decide, by decide, .inr ⟨by decide, rfl⟩⟩⟩
  exact apart x y (fun h => (by decide : (127 : ℤ) ≠ 64)
    (congrArg (fun e : square.Edge => e.val.a.1) h))
