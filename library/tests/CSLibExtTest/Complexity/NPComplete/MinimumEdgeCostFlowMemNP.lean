/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow

open MetaMathlibExt.BitstringEncoding

example : minimumEdgeCostFlowDec ∈ Cslib.Complexity.NP := minimumEdgeCostFlow_mem_NP

private def network : Inst :=
  (1000000, [(0, 1, 3, 2), (1, 2, 2, 0), (2, 0, 1, 0)], 0, 2, 2, 2)

-- A price of two covers both units on the first arc. The unused return arc may be omitted.
example : valid network [(0, 1, 2, 2), (1, 2, 2, 0)] := by decide

-- Two records for the same arc cannot split a flow to exceed capacity.
example : ¬ valid (2, [(0, 1, 1, 1)], 0, 1, 2, 2) [(0, 1, 1, 1), (0, 1, 1, 1)] := by
  decide

-- Enough enters the sink but one unit leaves again, so the net requirement fails.
example : ¬ valid network [(0, 1, 2, 2), (1, 2, 2, 0), (2, 0, 1, 0)] := by
  decide

-- A missing incoming arc at an intermediate vertex violates conservation.
example : ¬ valid network [(1, 2, 2, 0)] := by
  decide

-- A truncated certificate fails even before the semantic checks.
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan in
example : (bitDecode (α := Inst × Table) (delimit (bitEncode network) ++ [true])).isSome =
    false := by
  rw [decode_pair_isSome, afterFrame_delimit, show bitDecode (α := Table) [true] = none from rfl]
  exact Bool.and_false _

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow
