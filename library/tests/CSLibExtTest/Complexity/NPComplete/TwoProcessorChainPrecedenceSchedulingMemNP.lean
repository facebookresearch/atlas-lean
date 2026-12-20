/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceSchedulingMemNP

/-!
# Two-processor chain scheduling certificate tests

Exercise the index coverage, distinct arc positions, half-open task intervals and decoding
checks used by the NP verifier.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling

open MetaMathlibExt.BitstringEncoding

-- Task 1 starts exactly when task 0 finishes.
example : Check ([2, 1], 2, [(0, 1)], 3) ([0, 1, 2], [0, 2], [2, 3]) := by
  simp [Check, Covers, Each, ArcCheck, Overlap]

-- Omitting index 1 would hide a task that misses its deadline.
example : ¬ Check ([1, 2], 2, [], 1) ([0, 2], [0, 0], [1, 2]) := by
  intro h
  have := h.2.2.1.2 0 (by simp) (by decide)
  simp at this

-- Repeating an otherwise valid arc is not allowed.
example : ¬ Check ([2, 1], 2, [(0, 1), (0, 1)], 3) ([0, 1, 2], [0, 2], [2, 3]) := by
  intro h
  have ha := h.2.2.2.2.2.1
  exact ((ha 0 (by simp) (by decide)).2.2.2 1 (by simp) (by decide) (by decide)).1 rfl

-- Three tasks run together at time 2, despite starting at different times.
example : ¬ Check ([3, 2, 1], 2, [], 3) ([0, 1, 2, 3], [0, 1, 2], [3, 3, 3]) := by
  intro h
  have hc := h.2.2.2.2.2.2
  apply hc 0 (by simp) (by decide) 1 (by simp) (by decide) 2 (by simp) (by decide)
    (by decide) (by decide) (by decide)
  unfold Overlap
  decide

-- The empty schedule is valid, but a truncated certificate is not.
example :
    verify (bitEncode (([], 2, [], 1) : Instance), bitEncode (([0], [], []) : Cert)) = true := by
  simp [verify, bitDecode_bitEncode, Check, Covers, Each, ArcCheck]

example : verify (bitEncode (([], 2, [], 1) : Instance), [true]) = false := by
  have hw : bitDecode (α := Cert) [true] = none := rfl
  simp [verify, bitDecode_bitEncode, hw]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling
