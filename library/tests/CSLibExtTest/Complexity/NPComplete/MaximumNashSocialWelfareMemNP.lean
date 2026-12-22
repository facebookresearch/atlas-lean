/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumNashSocialWelfareMemNP

/-! # Tests of the maximum Nash social welfare verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : maximumNashSocialWelfareDec ∈ Cslib.Complexity.NP := maximumNashSocialWelfare_mem_NP

private def checkAllocation (i : MaximumNashSocialWelfareInstance) (b : List ℕ) : Bool :=
  verify (bitEncode i, bitEncode b)

-- The first agent receives both outside goods. The product is (1 + 2) * 4.
example : checkAllocation (3, [[1, 8, 2], [7, 4, 5]], 12) [0, 1, 0] = true := by decide +kernel
example : checkAllocation (3, [[1, 8, 2], [7, 4, 5]], 13) [0, 1, 0] = false := by decide +kernel

-- With no goods a nonempty family of agents has product zero.
example : checkAllocation (0, [[]], 0) [] = true := by decide +kernel
example : checkAllocation (0, [[]], 1) [] = false := by decide +kernel

-- Even a zero target does not excuse an invalid allocation or malformed input.
example : checkAllocation (1, [[1]], 0) [1] = false := by decide +kernel
example : checkAllocation (1, [[1]], 0) [] = false := by decide +kernel
example : checkAllocation (1, [[]], 0) [0] = false := by decide +kernel
example : checkAllocation (0, [], 0) [] = false := by decide +kernel
example : verify ([true], []) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare
