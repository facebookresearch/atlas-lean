/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTreesMemNP

/-!
# Tests of the tree multicommodity flow verifier

The same terminal pair occurs twice. Both amounts must count against the capacity, even when
the edge is listed backwards. A certificate must not leave out the second amount.
-/

namespace CSLibExtTest.Complexity.NPComplete.IntegralMultiCommodityFlowTreesMemNP

open MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees

example : integralMultiCommodityFlowTreesDec ∈ Cslib.Complexity.NP :=
  integralMultiCommodityFlowTrees_mem_NP

private def input (capacity : ℕ) : IntegralMultiCommodityFlowTreesInstance :=
  (2, [(1, 0, capacity)], [(0, 1), (0, 1)], 3)

private def witness : Cert :=
  ([1, 2], [[0]])

example (k : ℕ) : Accepts (input k) witness ↔ 3 ≤ k := by
  simp [input, witness, Accepts, Cut, load, valid, crosses, ends, edges]

-- One amount equal to the bound and within the capacity, but none for the second pair.
example : ¬Accepts (input 3) ([3], [[0]]) := by
  simp [input, Accepts]

-- An edge and its reverse give the right edge count for three vertices, but both cross the cut.
example : ¬Accepts (3, [(1, 0, 3), (0, 1, 3)], [(0, 1)], 3) ([3], [[0]]) := by
  intro h
  obtain ⟨-, S, hS, hc, -⟩ := h.2.2.2.2.2 (1, 0, 3) (by simp)
  obtain rfl := List.mem_singleton.mp hS
  exact absurd hc.2 (by decide)

example : integralMultiCommodityFlowTreesDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.IntegralMultiCommodityFlowTreesMemNP
