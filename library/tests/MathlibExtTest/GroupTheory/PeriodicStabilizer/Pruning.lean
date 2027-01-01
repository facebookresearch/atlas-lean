/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Pruning

/-! Deleting a common edge of two bigons gives a bigon on their other sides. -/

open Equiv Equiv.Perm MathlibExt.GroupTheory.PeriodicStabilizer

private def F : Perm (Bool × Bool) := (Equiv.refl Bool).prodCongr (swap false true)

example : Circuit (bypass F (false, false) (true, false)) (false, true) [(true, true)] := by
  have l : Circuit F (false, false) [(false, true)] := ⟨by decide, rfl, rfl⟩
  have r : Circuit F (true, false) [(true, true)] := ⟨by decide, rfl, rfl⟩
  exact l.bypass r (by rw [← l.mem_iff]; decide)
