/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacityMemNP

/-! # Checks for unit-capacity directed two-commodity flow certificates -/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacity

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow

example : unitCapacityDec ∈ Cslib.Complexity.NP :=
  directedTwoCommodityIntegralFlowUnitCapacity_mem_NP

-- Only three of the vertices are incident to arcs. The second demand is two.
private def sparse : Inst :=
  (2 ^ 40, [(0, 2, 1), (2, 0, 1), (2, 1, 1), (1, 0, 1)], (0, 2, 1), (2, 0, 2))

-- Two disjoint return routes: direct and via vertex 1.
example : verify (bitEncode sparse,
    bitEncode (α := Cert) ([(0, 2, 1)], [(2, 0, 1), (2, 1, 1), (1, 0, 1)])) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold check UnitWellFormed WellFormed passes balanced sparse arcs
  decide

-- Listing the direct arc twice does not deliver two units.
example : verify (bitEncode sparse,
    bitEncode (α := Cert) ([(0, 2, 1)], [(2, 0, 1), (2, 0, 1)])) ≠ true := by
  rw [Ne, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold check UnitWellFormed WellFormed passes balanced sparse arcs
  decide

-- Both units enter the sink, but the second route violates conservation at vertex 1.
example : verify (bitEncode sparse,
    bitEncode (α := Cert) ([(0, 2, 1)], [(2, 0, 1), (1, 0, 1)])) ≠ true := by
  rw [Ne, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold check UnitWellFormed WellFormed passes balanced sparse arcs
  decide

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacity
