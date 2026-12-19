/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.F3UnitChainsTotalTardinessMemNP

/-! # Certificate checks for three-machine unit flow shops with total tardiness -/

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness

open BitstringEncoding

example : f3UnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP :=
  f3UnitChainsTotalTardiness_mem_NP

-- A pair of jobs finishing at 3 and 6 incurs charges 1 and 2.
private def chain (k : ℕ) : F3UnitChainsTotalTardinessInstance := ([2, 4], [(0, 1)], k)

private def witness := table (chain 3) fun j k => 3 * j.val + k.val

example : verify (bitEncode (chain 3), witness) = true := by decide +kernel

example : verify (bitEncode (chain 2), witness) = false := by decide +kernel

-- The same start times still respect both copies of the arc, but duplicates are forbidden.
example : verify (bitEncode (([2, 4], [(0, 1), (0, 1)], 3) : F3UnitChainsTotalTardinessInstance),
    witness) = false := by decide +kernel

-- Distinct machines can be busy simultaneously; the precedence arc bars this pipeline.
private def pipeline := table (chain 3) fun j k => j.val + k.val

example : verify (bitEncode (([2, 4], [], 3) : F3UnitChainsTotalTardinessInstance),
    pipeline) = true := by decide +kernel

example : verify (bitEncode (chain 3), pipeline) = false := by decide +kernel

-- With no arcs, starting both jobs together still violates machine capacity.
example : verify (bitEncode (([2, 4], [], 3) : F3UnitChainsTotalTardinessInstance),
    table (chain 3) fun _ k => k.val) = false := by decide +kernel

-- With no jobs the table only needs its initial row.
example : verify (bitEncode (([], [], 0) : F3UnitChainsTotalTardinessInstance),
    table ([], [], 0) fun _ _ => 0) = true := by decide +kernel

example : verify ([true], witness) = false := by decide +kernel

example : verify (bitEncode (chain 3), []) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness
