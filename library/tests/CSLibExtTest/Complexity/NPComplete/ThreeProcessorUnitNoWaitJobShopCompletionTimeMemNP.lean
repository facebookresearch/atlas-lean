/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTimeMemNP

/-! # Checks on the total completion time verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTime

open JobShopScheduling (JobShopSchedulingInstance)
open MetaMathlibExt.BitstringEncoding (bitEncode)

example : threeProcessorUnitNoWaitJobShopCompletionTimeDec ∈ Cslib.Complexity.NP :=
  threeProcessorUnitNoWaitJobShopCompletionTime_mem_NP

private def accepts (i : JobShopSchedulingInstance) (rs : List Row) :=
  verify (bitEncode i, bitEncode rs)

-- Empty job collection, empty job, and malformed encodings on either tape.
example : accepts (3, [], 1) [] = true := by decide +kernel
example : accepts (3, [[]], 1) [(1, 1, [])] = false := by decide +kernel
example : verify ([true], []) = false := by decide +kernel
example : verify (bitEncode ((3, [], 1) : JobShopSchedulingInstance), [true]) = false := by
  decide +kernel

-- The two jobs can overlap on different processors. Their completions sum to three.
private def jobs (K : ℕ) : JobShopSchedulingInstance := (3, [[(1, 1), (1, 2)], [(1, 2)]], K)

private def schedule : List Row := [(3, 2, [(1, 0), (2, 1)]), (1, 1, [(2, 0)])]

example : accepts (jobs 3) schedule = true := by decide +kernel
example : accepts (jobs 2) schedule = false := by decide +kernel

-- A forged suffix sum, a wait within a job, and a collision between jobs.
example : accepts (jobs 2) [(2, 2, [(1, 0), (2, 1)]), (1, 1, [(2, 0)])] = false := by decide +kernel
example : accepts (jobs 4) [(4, 3, [(1, 0), (2, 2)]), (1, 1, [(2, 0)])] = false := by decide +kernel
example : accepts (jobs 4) [(4, 2, [(1, 0), (2, 1)]), (2, 2, [(2, 1)])] = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopCompletionTime
