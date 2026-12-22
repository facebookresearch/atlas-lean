/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationMemNP

/-! # Tests of the strong connectivity augmentation verifier -/

namespace CSLibExtTest.Complexity.NPComplete.StrongConnectivityAugmentationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation

example : strongConnectivityAugmentationDec ∈ Cslib.Complexity.NP :=
  strongConnectivityAugmentation_mem_NP

private def passes (i : StrongConnectivityAugmentationInstance) (c : Certificate) : Bool :=
  verify (bitEncode i, bitEncode c)

-- No vertex means no walk obligations. The bound must still be positive.
example : passes (0, [], [], 1) ([], [], [], []) = true := by decide
example : passes (0, [], [], 0) ([], [], [], []) = false := by decide
example : verify ([], bitEncode (([], [], [], []) : Certificate)) = false := by decide

-- Only the reverse arc costs three. The walks use both parts of the augmented arc list.
private def instanceWithBudget (b : ℕ) : StrongConnectivityAugmentationInstance :=
  (2, [(0, 1)], [[1, 2], [3, 1]], b)

private def paths : List Routes := [([0], [0]), ([1, 0], [0, 1])]

example : passes (instanceWithBudget 3) ([(1, 0)], [3], [0, 1], paths) = true := by decide
example : passes (instanceWithBudget 2) ([(1, 0)], [3], [0, 1], paths) = false := by decide
example : passes (instanceWithBudget 2) ([(1, 0)], [2], [0, 1], paths) = false := by decide

-- A missing reverse arc, duplicate vertex labels, and an unpriced arc are all rejected.
example : passes (instanceWithBudget 3) ([], [], [0, 1], paths) = false := by decide
example : passes (instanceWithBudget 3) ([], [], [0, 0], [([0], [0]), ([0], [0])]) = false := by
  decide
example : passes (instanceWithBudget 3) ([(1, 0)], [], [0, 1], paths) = false := by decide

-- Listing the reverse arc twice does not buy it twice for the price of one.
example : passes (instanceWithBudget 3) ([(1, 0), (1, 0)], [3, 3], [0, 1], paths) = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.StrongConnectivityAugmentationMemNP
