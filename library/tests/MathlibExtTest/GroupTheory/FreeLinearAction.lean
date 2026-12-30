/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeLinearAction

open FreeLinearAction

/-- A two-edge polygon can go forward on one generator and backward on another, even with
multiplier minus one. -/
example : ∃ E, Stage E ∧ ∃ x, Path E [(0, true), (1, false)] x (-x + seed) := by
  let C : Cycle 2 := ⟨fun i => if i = 0 then (0, true) else (1, false), by decide, by decide⟩
  obtain ⟨_, h, hr⟩ := initial
  obtain ⟨E, _, hd, _, x, hx⟩ := C.solve h hr (show (-1 : K) ≠ 0 by simp) seed
  have hw : C.word = [(0, true), (1, false)] := by unfold C; decide
  exact ⟨E, hd, x, by simpa [hw] using hx⟩
