/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProductsMemNP

/-! # Tests of the left-deep join verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts

example : optimalLeftDeepJoinTreeCrossProductsDec ∈ Cslib.Complexity.NP :=
  optimalLeftDeepJoinTreeCrossProducts_mem_NP

private def check (i : OptimalLeftDeepJoinTreeCrossProductsInstance) (order : List ℕ) : Bool :=
  verify (i, order)

private abbrev three : OptimalLeftDeepJoinTreeCrossProductsInstance :=
  ([2, 3, 5], [(0, 1, 1, 2), (1, 2, 1, 3)], 8)

-- With these selectivities the cost is 8 in the first order and 10 in the second.
example : check three [0, 1, 2] = true := by decide +kernel

example : check three [1, 2, 0] = false := by decide +kernel

-- A one-relation tree costs zero. A repeated index does not certify a permutation.
example : check ([5], [], 0) [0] = true := by decide +kernel

example : check ([1, 1], [], 9) [0, 0] = false := by decide +kernel

-- A positive fractional cost cannot pass a zero bound.
example : check ([1, 1], [(0, 1, 1, 2)], 0) [0, 1] = false := by decide +kernel

-- Reject both a zero denominator and duplicate selectivity keys.
example : check ([1, 1], [(0, 1, 1, 0)], 9) [0, 1] = false := by decide +kernel

example : check ([1, 1], [(0, 1, 1, 2), (0, 1, 1, 3)], 9) [0, 1] = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts
