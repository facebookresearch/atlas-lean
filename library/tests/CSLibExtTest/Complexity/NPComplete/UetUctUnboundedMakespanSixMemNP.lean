/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UetUctUnboundedMakespanSixMemNP

/-! # Tests for the six-slot UET-UCT verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix

open MetaMathlibExt.BitstringEncoding
open UetUctScheduling (UetUctSchedulingInstance)

example : uetUctUnboundedMakespanSixDec ∈ Cslib.Complexity.NP :=
  uetUctUnboundedMakespanSix_mem_NP

private def twoJobs (arcs : List (ℕ × ℕ)) : List Bool :=
  bitEncode ((2, [1, 1], arcs, 6) : UetUctSchedulingInstance)

private def witness (ids times processors : List ℕ) : List Bool :=
  bitEncode (ids, times, processors)

-- In consecutive slots a dependency is allowed only on a shared processor.
example : verify (twoJobs [(0, 1)], witness [0, 1] [4, 5] [0, 0]) = true := by decide
example : verify (twoJobs [(0, 1)], witness [0, 1] [4, 5] [0, 1]) = false := by decide
example : verify (twoJobs [(0, 1)], witness [0, 1] [3, 5] [0, 1]) = true := by decide

-- Distinct simultaneous jobs cannot share a processor or hide a collision by repeating an index.
example : verify (twoJobs [], witness [0, 1] [0, 0] [1, 1]) = false := by decide
example : verify (twoJobs [], witness [0, 0] [0, 0] [1, 1]) = false := by decide
example : verify (twoJobs [], witness [0, 1] [0, 0] [1, 0]) = true := by decide

-- Even a missing predecessor that would default to slot zero must be rejected.
example : verify (twoJobs [(2, 1)], witness [0, 1] [0, 2] [0, 1]) = false := by decide
example : verify (twoJobs [(0, 1), (1, 0)], witness [0, 1] [0, 2] [0, 1]) = false := by decide
-- Reject a missed deadline and an undecodable input.
example : verify (twoJobs [], witness [0, 1] [0, 6] [0, 1]) = false := by decide
example : verify ([true], []) = false := by decide

-- The single bit `false` is another binary payload for two processors.
example : verify (delimit [false] ++ bitEncode (([1, 1], [], 6) : List ℕ × List (ℕ × ℕ) × ℕ),
    witness [0, 1] [0, 0] [0, 1]) = true := by decide

-- A feasible serial schedule does not waive the processor-count or makespan restriction.
example : verify (bitEncode ((1, [1, 1], [], 6) : UetUctSchedulingInstance),
    witness [0, 1] [0, 1] [0, 0]) = false := by decide
example : verify (bitEncode ((2, [1, 1], [], 5) : UetUctSchedulingInstance),
    witness [0, 1] [0, 1] [0, 0]) = false := by decide

-- With no jobs the index comparison against the sentinel has no pairs to check.
example : verify (bitEncode ((1, [], [], 6) : UetUctSchedulingInstance), witness [] [] []) =
    true := by decide

end MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix
