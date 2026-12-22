/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness

example : twoProcessorUnitSizeChainsMaxLatenessDec ∈ Cslib.Complexity.NP :=
  twoProcessorUnitSizeChainsMaxLateness_mem_NP

-- A negative due date and a positive bound: completion at 1 gives lateness exactly 2.
example : accepts (([(1, 0, 1)], [], (2, 0)), ([0, 1], [0], [1], [2])) := by
  simp [accepts, dates, slots, arcs, indices, start]

-- The index list cannot hide position 1 even if both list lengths are present.
example : ¬ indices ([(1, 1, 0), (1, 1, 0)], [], (0, 0)) ([0, 2], [], [], []) := by
  simp [indices]

-- Three size-one tasks cannot occupy a slot together.
example : ¬ slots ([(1, 1, 0), (1, 1, 0), (1, 1, 0)], [], (0, 0))
    ([0, 1, 2, 3], [0, 0, 0], [], []) := by
  intro h
  have := h 0 (by simp) (by decide) 1 (by simp) (by decide) rfl
  exact (by decide : ¬ (0 = 2 ∨ 1 = 2))
    (((this.resolve_left (by decide)).2) 2 (by simp) (by decide) rfl)

-- Repeated occurrences are rejected even though their endpoints and start times agree.
example : ¬ arcs ([(1, 1, 0), (1, 2, 0)], [(0, 1), (0, 1)], (0, 0))
    ([0, 1, 2], [0, 1], [], []) := by
  intro h
  exact Nat.zero_ne_one ((h 0 (by simp) (by decide)).2.2.2 1 (by simp) (by decide) (.inl rfl))

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness
