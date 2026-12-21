/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PeriodicEventSchedulingHardness

/-!
# Tests for the reduction to periodic event scheduling
-/

namespace CSLibExtTest.Complexity.NPComplete.PeriodicEventSchedulingHardness

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec periodicEventSchedulingDec :=
  satDec_polyManyOneRed_periodicEventScheduling

-- No edge frames: the vertex count and period still appear in the right order.
example : scheduleBits (bitEncode ((0, [], 3) : ℕ × List (ℕ × ℕ) × ℕ)) =
    bitEncode ((0, 3, []) : PeriodicEventSchedulingInstance) := by
  rw [scheduleBits_encode]
  rfl

-- The two endpoint fields exchange the empty encoding of zero and a nonempty encoding.
example : scheduleBits (bitEncode ((3, [(0, 2), (2, 0)], 3) : ℕ × List (ℕ × ℕ) × ℕ)) =
    bitEncode ((3, 3, [(0, 2, (1, 0), (2, 0)), (2, 0, (1, 0), (2, 0))]) :
      PeriodicEventSchedulingInstance) := by
  rw [scheduleBits_encode]
  rfl

-- Returning from time two to time zero needs a positive tension despite the negative difference.
example : PeriodicEventSchedulingFeasible (3, 3, [(2, 0)].map asActivity) := by
  refine ⟨id, fun _ h => h, fun a ha => ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
  subst a
  exact ⟨1, by decide, by decide, by unfold Int.ModEq; decide⟩

-- The four-clique used for undecodable SAT input cannot be scheduled at period three.
example : periodicEventSchedulingDec (scheduleBits (bitEncode ((4,
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3) : ℕ × List (ℕ × ℕ) × ℕ))) = false := by
  rw [scheduleBits_encode, Bool.eq_false_iff, ne_eq, schedule_iff (by decide)]
  exact not_colorable_noCol

end CSLibExtTest.Complexity.NPComplete.PeriodicEventSchedulingHardness
