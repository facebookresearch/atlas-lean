/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UetUctSchedulingMemNP

/-! # Tests of the UET-UCT schedule verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.UetUctScheduling

open MetaMathlibExt.BitstringEncoding

example : uetUctSchedulingDec ∈ Cslib.Complexity.NP := uetUctScheduling_mem_NP

private def chain : UetUctSchedulingInstance := (2, [1, 1], [(0, 1)], 3)

-- A single slot between starts suffices on the same processor but not across processors.
example : check chain [(0, 0, 1, 0), (1, 1, 2, 0)] = true := by decide
example : check chain [(0, 0, 1, 0), (1, 1, 2, 1)] = false := by decide
example : check chain [(0, 0, 1, 0), (1, 2, 3, 1)] = true := by decide

-- The intermediate time cannot equal the start. Repeating a task cannot cover a missing one.
example : check chain [(0, 0, 0, 0), (1, 1, 2, 1)] = false := by decide
example : check chain [(0, 0, 1, 0), (0, 2, 3, 1)] = false := by decide

-- Collisions are checked even without an arc. A loop cannot increase the start time.
example : check (1, [1, 1], [], 1) [(0, 0, 1, 0), (1, 0, 1, 0)] = false := by decide
example : check (1, [1], [(0, 0)], 2) [(0, 0, 1, 0)] = false := by decide

-- No task needs a slot. Malformed input or certificate frames still fail.
example : verify (bitEncode ((1, [], [], 0) : UetUctSchedulingInstance), []) = true := by decide
example : verify ([], []) = false := by decide
example : verify (bitEncode chain, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.UetUctScheduling
