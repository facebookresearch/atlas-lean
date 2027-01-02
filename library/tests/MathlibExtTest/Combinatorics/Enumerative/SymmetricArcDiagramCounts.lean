/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.BellStirlingSum
import MathlibExt.Combinatorics.Enumerative.SymmetricArcDiagramCounts

/-!
# Tests for the counts of arc diagrams

The Bell-type count is compared with an enumeration for small `n`, including `n = 0`, which the
theorem leaves out.
-/

namespace MetaMathlibExtTest.SymmetricArcDiagramCounts

open MetaMathlibExt.ArcDiagram

-- By enumeration there is one diagram on `0`, `1` and `2` nodes, as `B_0 = B_1 = 1`.
example : (bellDiagrams 0).card = 1 ∧ (bellDiagrams 1).card = 1 ∧ (bellDiagrams 2).card = 1 := by
  decide

-- On three nodes, only the first and the last can share a block.
example : (bellDiagrams 3).card = 2 := by
  rw [card_bellDiagrams 3 (by decide), MetaMathlibExt.bell_eq_sum_stirlingSecond]
  decide

example : (bellDiagrams 3).card = 2 := by decide

example : (bellDiagrams 6).card = 52 := by
  rw [card_bellDiagrams 6 (by decide), MetaMathlibExt.bell_eq_sum_stirlingSecond]
  decide

-- The symmetric diagrams with crossings on three nodes have one or three isolated nodes.
example : symmetricCrossingCount 3 2 = 0 := by
  by_contra h
  exact absurd (arcDiagram_counts.2.2.2.2.1 3 2 h) (by decide)

end MetaMathlibExtTest.SymmetricArcDiagramCounts
