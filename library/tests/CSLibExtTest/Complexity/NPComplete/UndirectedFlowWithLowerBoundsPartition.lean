/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsPartition

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegral

open BitstringEncoding

-- No item vertices: the unit edge still meets the requirement.
example : nonIntegralDec (bitEncode (partitionNetwork [])) = true := by
  rw [nonIntegralDec_partitionNetwork (by simp)]
  exact ⟨[], .slnil, rfl⟩

-- Equal weights at distinct positions give distinct intermediate vertices.
example : partitionNetwork [5, 5] =
    (5, [(1, 2, 1, 1), (0, 3, 5, 5), (0, 4, 5, 5), (1, 3, 5, 5), (1, 4, 5, 5)], 1, 2, 1) := by
  rw [partitionNetwork_eq]
  rfl

example : nonIntegralDec (bitEncode (partitionNetwork [5, 5])) = true := by
  rw [nonIntegralDec_partitionNetwork (by simp)]
  exact ⟨[5], (List.Sublist.refl _).cons 5, rfl⟩

-- A fractional flow cannot split one item, even if its weight is even.
example : nonIntegralDec (bitEncode (partitionNetwork [2])) = false := by
  rw [Bool.eq_false_iff, ne_eq, nonIntegralDec_partitionNetwork (by simp)]
  rintro ⟨s, hs, he⟩
  rcases List.sublist_singleton.mp hs with rfl | rfl <;> simp at he

end MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegral
