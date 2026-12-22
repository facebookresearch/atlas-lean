/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopMemNP

/-! # Tests of the three-processor unit-time job-shop verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling (JobShopSchedulingInstance)

example : threeProcessorUnitJobShopDec ∈ Cslib.Complexity.NP := threeProcessorUnitJobShop_mem_NP

private def accepts (i : JobShopSchedulingInstance) (rs : List Row) : Bool :=
  verify (bitEncode i, bitEncode rs)

-- Two jobs may use different processors simultaneously and exchange them at the next tick.
example : accepts (3, [[(1, 1), (1, 2)], [(1, 2), (1, 1)]], 2)
    [(0, [(1, 0), (2, 1)]), (1, [(2, 0), (1, 1)])] = true := by decide +kernel

-- Distinct labels cannot hide a slot collision; a repeated label is invalid in its own right.
example : accepts (3, [[(1, 1)], [(1, 1)]], 2)
    [(0, [(1, 0)]), (1, [(1, 0)])] = false := by decide

example : accepts (3, [[(1, 1)], [(1, 1)]], 2)
    [(0, [(1, 0)]), (0, [(1, 1)])] = false := by decide

-- Neither a simultaneous start within a job nor a start at the deadline works.
example : accepts (3, [[(1, 1), (1, 2)]], 2) [(0, [(1, 0), (2, 0)])] = false := by decide
example : accepts (3, [[(1, 1)]], 2) [(0, [(1, 2)])] = false := by decide

-- The one-bit payload [false] also decodes as 2. A start at 1 meets that deadline.
open MetaMathlibExt.BitstringEncoding (delimit) in
example : verify (delimit (bitEncode (3 : ℕ)) ++
    delimit (bitEncode ([[(1, 1)]] : List (List (ℕ × ℕ)))) ++ [false],
    bitEncode ([(0, [(1, 1)])] : List Row)) = true := by decide

-- Empty collections of jobs are allowed, but empty jobs and incomplete frames are not.
example : accepts (3, [], 1) [] = true := by decide
example : accepts (3, [[]], 1) [(0, [])] = false := by decide
example : verify (bitEncode ((3, [], 1) : JobShopSchedulingInstance), [true]) = false := by decide
example : verify ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop
