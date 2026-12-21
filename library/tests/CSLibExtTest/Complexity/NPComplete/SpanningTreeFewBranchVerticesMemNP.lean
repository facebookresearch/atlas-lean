/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SpanningTreeFewBranchVerticesMemNP

/-!
# Certificates for SPANNING TREE WITH AT MOST K BRANCH VERTICES

The star has a non-root centre and edges in both orientations. Its centre needs an exception,
whereas the middle vertex of a path fits exactly in two neighbour slots.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices

open MetaMathlibExt.BitstringEncoding

private def star (k : ℕ) : SpanningTreeFewBranchVerticesInstance :=
  (4, [(0, 1), (1, 2), (3, 1)], k)

private def starCert (bs : List ℕ) : Certificate :=
  ([(0, 1), (1, 2), (3, 1)], bs, [(0, 0, 1, 1), (1, 1, 0, 2), (2, 2, 1, 1), (3, 2, 1, 1)])

example : verify (bitEncode (star 1), bitEncode (starCert [1])) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- The exception exceeds the budget; dropping it leaves vertex 3 without an allowed parent.
example : branchCheck (star 0) (starCert [1]) = false := by decide
example : branchCheck (star 0) (starCert []) = false := by decide

example : branchCheck (3, [(0, 1), (1, 2)], 0)
    ([(0, 1), (1, 2)], [], [(0, 0, 1, 1), (1, 1, 0, 2), (2, 2, 1, 1)]) = true := by decide

-- Only the singleton has a root. Repeated keys cannot cover a missing vertex.
example : branchCheck (1, [], 0) ([], [], [(0, 0, 0, 0)]) = true := by decide
example : branchCheck (0, [], 0) ([], [], []) = false := by decide
example : branchCheck (2, [], 0) ([], [], [(0, 0, 0, 0), (0, 0, 0, 0)]) = false := by decide

-- Mutually allowed edges cannot justify a cycle of parent choices.
example : branchCheck (3, [(1, 2)], 0)
    ([(1, 2)], [], [(0, 0, 0, 0), (1, 1, 2, 2), (2, 1, 1, 1)]) = false := by decide

example : verify (bitEncode (star 1), [true]) = false := by
  have hw : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, hw]

example : spanningTreeFewBranchVerticesDec ∈ Cslib.Complexity.NP :=
  spanningTreeFewBranchVertices_mem_NP

end MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices
