/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.InducedCycleMemNP

/-!
# Tests for INDUCED CYCLE membership in NP

Check the verifier on a square with isolated vertices, then vary the graph and the table.
-/

namespace CSLibExtTest.Complexity.NPComplete.InducedCycleMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.InducedCycle
open MetaMathlibExt.Complexity.NPComplete.InducedPath (InducedPathInstance WellFormed)

example : inducedCycleDec ∈ Cslib.Complexity.NP := inducedCycle_mem_NP

private abbrev square : InducedPathInstance := (100, [(0, 1), (2, 1), (2, 3), (0, 3)], 4)

private abbrev cert : ℕ × List (ℕ × ℕ) := (4, [(0, 0), (1, 1), (2, 2), (3, 3)])

-- The last edge closes the cycle; edge orientations do not matter.
example : verify (bitEncode square, bitEncode cert) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed CycleTable Consecutive
  decide

-- A chord disqualifies the same four vertices in the same order.
example : verify (bitEncode ((100, (0, 2) :: square.2.1, 4) : InducedPathInstance),
    bitEncode cert) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed CycleTable Consecutive
  decide

-- A path has the consecutive edges but lacks the closing edge.
example : verify (bitEncode ((4, [(0, 1), (1, 2), (2, 3)], 4) : InducedPathInstance),
    bitEncode cert) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed CycleTable Consecutive
  decide

-- Missing position two is detected even though the listed vertices have the right adjacencies.
example : verify (bitEncode square,
    bitEncode ((4, [(0, 0), (1, 1), (3, 3)]) : ℕ × List (ℕ × ℕ))) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed CycleTable Consecutive
  decide

-- Alternating the endpoints of one edge preserves adjacency but is not injective.
example : verify (bitEncode square,
    bitEncode ((4, [(0, 0), (1, 1), (2, 0), (3, 1)]) : ℕ × List (ℕ × ℕ))) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed CycleTable Consecutive
  decide

-- A truncated certificate cannot supply a cycle length.
example : verify (bitEncode square, [true]) = false := by
  have h : bitDecode (α := ℕ × List (ℕ × ℕ)) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.InducedCycleMemNP
