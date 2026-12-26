/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTreesMemNP
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify

/-!
# Tests of the tree multicommodity flow verifier

The same terminal pair occurs twice. Both amounts must count against the capacity, even when
the edge is listed backwards. A forged mask must not hide the second amount.
-/

namespace CSLibExtTest.Complexity.NPComplete.IntegralMultiCommodityFlowTreesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees
open Cslib.Complexity.Karp.SSVerify (pick)

example : integralMultiCommodityFlowTreesDec ∈ Cslib.Complexity.NP :=
  integralMultiCommodityFlowTrees_mem_NP

private theorem accepts_iff (i : IntegralMultiCommodityFlowTreesInstance) (c : Cert) :
    verify (bitEncode i, bitEncode c) = true ↔ Accepts i c := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    check_iff (bitDecode_bitEncode i) (bitDecode_bitEncode c)]

private def input (capacity : ℕ) : IntegralMultiCommodityFlowTreesInstance :=
  (2, [(1, 0, capacity)], [(0, 1), (0, 1)], 3)

private def witness (mask : List Bool) (load : ℕ) : Cert :=
  ([1, 2], [([0], [true], mask, load)])

example (k : ℕ) : verify (bitEncode (input k), bitEncode (witness [true, true] 3)) = true ↔
    3 ≤ k := by
  rw [accepts_iff]
  simp [input, witness, Accepts, RowOK, valid, crosses, ends, edges, pick]

example : verify (bitEncode (input 2), bitEncode (witness [true, false] 1)) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  simp [input, witness, Accepts, RowOK, crosses]

-- An edge and its reverse give the right edge count for three vertices, but both cross the cut.
example : verify (bitEncode ((3, [(1, 0, 3), (0, 1, 3)], [(0, 1)], 3) :
    IntegralMultiCommodityFlowTreesInstance),
    bitEncode (([3], [([0], [true, true], [true], 3)]) : Cert)) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  intro h
  obtain ⟨r, hr, hrow⟩ := (h.2.2.2.2.2 (1, 0, 3) (by simp)).2
  simp only [List.mem_singleton] at hr
  subst r
  exact absurd hrow.2.2.1 (by decide)

example : verify ([], bitEncode (witness [true, true] 3)) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.IntegralMultiCommodityFlowTreesMemNP
