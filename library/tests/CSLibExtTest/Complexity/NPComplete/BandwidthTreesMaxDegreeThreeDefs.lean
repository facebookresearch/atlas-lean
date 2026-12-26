/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeDefs

/-!
# Tests for the BANDWIDTH for trees of maximum degree 3 definitions

A plain import unfolds the exposed definitions.
-/

namespace CSLibExtTest.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeDefs

open MetaMathlibExt.Complexity.NPComplete BandwidthTreesMaxDegreeThree

-- An undecodable bit string is a no-instance.
example : bandwidthTreesMaxDegreeThreeDec [] = false := rfl

-- The definitions unfold by `Iff.rfl` through a plain import.
open Classical in
example : WellFormed (1, [], 1) ↔ Bandwidth.WellFormed (1, [], 1) ∧ (Graph (1, [], 1)).IsTree ∧
    (∀ v, (Graph (1, [], 1)).degree v ≤ 3) ∧ 0 < 1 ∧ 1 ≤ 1 := Iff.rfl

end CSLibExtTest.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeDefs
