/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorOpenShopSchedulingMemNP

/-! # Three-processor open-shop certificate tests -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOpenShopScheduling

open BitstringEncoding OpenShopScheduling

example : threeProcessorOpenShopSchedulingDec ∈ Cslib.Complexity.NP :=
  threeProcessorOpenShopScheduling_mem_NP

-- No jobs require no start times, but the deadline must still be positive.
example : verify (bitEncode ((3, [], 1) : OpenShopSchedulingInstance), []) = true := by decide
example : verify (bitEncode ((3, [], 0) : OpenShopSchedulingInstance), []) = false := by decide
example : verify ([true], []) = false := by decide

-- An empty interval inside another task of the same job does not conflict with it.
example : verify (bitEncode ((3, [[2, 0, 1]], 3) : OpenShopSchedulingInstance),
    bitEncode ([(0, [(0, 2), (1, 1), (2, 3)])] : List Row)) = true := by decide

-- Distinct jobs must still start at different times on each processor.
private def zeros : List Slot := [(0, 0), (0, 0), (0, 0)]
private def twins : Bits := bitEncode ((3, [[0, 0, 0], [0, 0, 0]], 1) : OpenShopSchedulingInstance)

example : verify (twins, bitEncode ([(0, zeros), (1, zeros)] : List Row)) = false := by decide

-- Giving both rows the same tag cannot evade the comparison.
example : verify (twins, bitEncode ([(0, zeros), (0, zeros)] : List Row)) = false := by decide

example : verify (twins, bitEncode ([(0, zeros), (1, [(1, 1), (1, 1), (1, 1)])] : List Row)) =
    true := by decide

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOpenShopScheduling
