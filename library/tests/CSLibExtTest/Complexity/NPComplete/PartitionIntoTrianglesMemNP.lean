/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesMemNP

/-!
# PARTITION INTO TRIANGLES: membership and certificate checks
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoTrianglesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles

example : partitionIntoTrianglesDec ∈ Cslib.Complexity.NP := partitionIntoTriangles_mem_NP

-- The empty partition covers the empty graph. A missing instance frame is not the empty graph.
example : verify (bitEncode ((0, []) : PartitionIntoTrianglesInstance), []) = true := by
  have hw : bitDecode (α := Triples) [] = some [] := by decide +kernel
  rw [verify_iff (bitDecode_bitEncode _) hw]
  simp [WellFormed, Valid]

example (w : List Bool) : verify ([], w) = false := by
  have hx : bitDecode (α := PartitionIntoTrianglesInstance) [] = none := by decide +kernel
  simp [verify, hx]

private abbrev cycle : PartitionIntoTrianglesInstance := (3, [(0, 1), (1, 2), (2, 0)])

-- A noncanonical encoding of vertex 2 still matches the incident edges in either orientation.
example : verify (bitEncode cycle, delimit (delimit [false] ++ delimit [] ++ delimit [true])) =
    true := by
  have hw : bitDecode (α := Triples) (delimit (delimit [false] ++ delimit [] ++ delimit [true])) =
      some [[2, 0, 1]] := by decide +kernel
  rw [verify_iff (bitDecode_bitEncode _) hw]
  simp [WellFormed, Valid, Triangle]

-- Two different encodings of vertex 2 cannot stand in for two distinct vertices.
example : verify (bitEncode cycle,
    delimit (delimit [false] ++ delimit [false, true] ++ delimit [true])) = false := by
  have hw : bitDecode (α := Triples)
      (delimit (delimit [false] ++ delimit [false, true] ++ delimit [true])) =
      some [[2, 2, 1]] := by decide +kernel
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) hw]
  simp [Valid]

-- Two genuine triangles of the right total size still cannot share a vertex.
example : verify (bitEncode ((6, cycle.2 ++ [(2, 3), (3, 4), (4, 2)]) :
    PartitionIntoTrianglesInstance), bitEncode ([[0, 1, 2], [2, 3, 4]] : Triples)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Valid]

-- Covering all vertices is not sufficient when the closing edge is missing.
example : verify (bitEncode ((3, [(0, 1), (1, 2)]) : PartitionIntoTrianglesInstance),
    bitEncode ([[0, 1, 2]] : Triples)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Valid, Triangle]

-- A reversed duplicate edge invalidates an otherwise feasible instance.
example : verify (bitEncode ((3, (1, 0) :: cycle.2) : PartitionIntoTrianglesInstance),
    bitEncode ([[0, 1, 2]] : Triples)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [WellFormed]

end CSLibExtTest.Complexity.NPComplete.PartitionIntoTrianglesMemNP
