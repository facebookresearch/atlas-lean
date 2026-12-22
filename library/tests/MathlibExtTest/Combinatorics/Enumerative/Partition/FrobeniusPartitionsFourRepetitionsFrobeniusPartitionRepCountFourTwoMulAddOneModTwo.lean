/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.FrobeniusPartitionsFourRepetitionsFrobeniusPartitionRepCountFourTwoMulAddOneModTwo

/-!
# Tests for evenness of Frobenius partitions of `2N + 1`

The examples cover even and odd positive indices in all four nonzero residue classes modulo
five, at weights thirteen, fifteen, seventeen, and nineteen.

## References

* Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4 Repetitions*,
  INTEGERS 25 (2025), Article A17, Theorem 3.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace FrobeniusPartitionsFourRepetitionsFrobeniusPartitionRepCountFourTwoMulAddOneModTwo

public section

example : MetaMathlibExt.frobeniusPartitionRepCount 4 13 ≡ 0 [MOD 2] := by
  simpa using MetaMathlibExt.frobeniusPartitionRepCount_four_two_mul_add_one_mod_two
    (N := 6) (by decide) (by decide)

example : 2 ∣ MetaMathlibExt.frobeniusPartitionRepCount 4 15 := by
  apply Nat.modEq_zero_iff_dvd.mp
  simpa using MetaMathlibExt.frobeniusPartitionRepCount_four_two_mul_add_one_mod_two
    (N := 7) (by decide) (by decide)

example : MetaMathlibExt.frobeniusPartitionRepCount 4 17 ≡ 0 [MOD 2] := by
  simpa using MetaMathlibExt.frobeniusPartitionRepCount_four_two_mul_add_one_mod_two
    (N := 8) (by decide) (by decide)

example : 2 ∣ MetaMathlibExt.frobeniusPartitionRepCount 4 19 := by
  apply Nat.modEq_zero_iff_dvd.mp
  simpa using MetaMathlibExt.frobeniusPartitionRepCount_four_two_mul_add_one_mod_two
    (N := 9) (by decide) (by decide)

end

end FrobeniusPartitionsFourRepetitionsFrobeniusPartitionRepCountFourTwoMulAddOneModTwo
end MathlibExtTest.Combinatorics.Enumerative.Partition
