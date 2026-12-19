/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OverpartitionsOddPartsDistinctPartsBipartitionEqSumPartitionTriangular

/-!
# Tests for the triangular sum counting bipartitions into distinct parts

Degrees five and six exercise the exclusion and inclusion of the triangular shift six.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 12.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace OverpartitionsOddPartsDistinctPartsBipartitionEqSumPartitionTriangular

open MetaMathlibExt

example : distinctPartsBipartitionCount 5 =
    Fintype.card (Nat.Partition 5) + Fintype.card (Nat.Partition 4) +
      Fintype.card (Nat.Partition 2) := by
  have hset : (Finset.range (5 + 1)).filter (fun k => k * (k + 1) / 2 ≤ 5) =
      {0, 1, 2} := by decide
  simpa [hset, Finset.sum_insert, Finset.sum_singleton, add_comm, add_left_comm,
    add_assoc] using distinctPartsBipartition_eq_sum_partition_triangular 5

example : distinctPartsBipartitionCount 6 =
    Fintype.card (Nat.Partition 6) + Fintype.card (Nat.Partition 5) +
      Fintype.card (Nat.Partition 3) + 1 := by
  have hset : (Finset.range (6 + 1)).filter (fun k => k * (k + 1) / 2 ≤ 6) =
      {0, 1, 2, 3} := by decide
  simpa [hset, Finset.sum_insert, Finset.sum_singleton, Fintype.card_unique, add_comm,
    add_left_comm, add_assoc] using distinctPartsBipartition_eq_sum_partition_triangular 6

example : distinctPartsBipartitionCount 0 = 1 := by
  simpa [Finset.filter_singleton] using distinctPartsBipartition_eq_sum_partition_triangular 0

end OverpartitionsOddPartsDistinctPartsBipartitionEqSumPartitionTriangular
end MathlibExtTest.Combinatorics.Enumerative
