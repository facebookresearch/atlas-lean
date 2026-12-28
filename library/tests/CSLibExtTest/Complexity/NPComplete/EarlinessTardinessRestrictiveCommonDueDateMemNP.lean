/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDateMemNP

/-!
# Tests for the restrictive common due date verifier

The two jobs below finish on opposite sides of the due date. We also check the label and
non-overlap conditions separately, and test rejection at the boundary of restrictiveness.
-/

namespace CSLibExtTest.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDateMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate

private def accepts (i : EarlinessTardinessRestrictiveCommonDueDateInstance)
    (w : Certificate) : Bool := verify (bitEncode i, bitEncode w)

private theorem accepts_iff (i : EarlinessTardinessRestrictiveCommonDueDateInstance)
    (w : Certificate) : accepts i w = true ↔ checks i w := by
  simp [accepts, verify, test_iff (bitDecode_bitEncode i) (bitDecode_bitEncode w)]

-- One early and one late, touching at time one. Both deviations count.
example : accepts ([1, 2], 2, 2) (3, 2, [1, 1], [(1, 0, 1), (2, 1, 3)]) = true := by
  rw [accepts_iff]
  simp only [checks, Aligned, nextRow, separate]
  decide

example : accepts ([1, 2], 2, 1) (3, 2, [1, 1], [(1, 0, 1), (2, 1, 3)]) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  simp only [checks, Aligned, nextRow, separate]
  decide

-- A false claim that the early job has zero deviation cannot lower the total.
example : accepts ([1, 2], 2, 1) (3, 1, [0, 1], [(1, 0, 1), (2, 1, 3)]) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  simp only [checks, Aligned, nextRow, separate]
  decide

-- Distinct jobs cannot share a slot, even by reusing the same label.
example : accepts ([1, 1], 1, 0) (2, 0, [0, 0], [(1, 0, 1), (2, 0, 1)]) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  simp only [checks, Aligned, nextRow, separate]
  decide

example : accepts ([1, 1], 1, 0) (2, 0, [0, 0], [(1, 0, 1), (1, 0, 1)]) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  simp only [checks, Aligned, nextRow, separate]
  decide

-- The due date must be strictly smaller than the total processing time.
example : accepts ([1], 1, 0) (1, 0, [0], [(1, 0, 1)]) = false := by
  rw [← Bool.not_eq_true, accepts_iff]
  simp only [checks, Aligned, nextRow, separate]
  decide

example : verify ([true], []) = false := by decide

example : earlinessTardinessRestrictiveCommonDueDateDec ∈ Cslib.Complexity.NP :=
  earlinessTardinessRestrictiveCommonDueDate_mem_NP

end CSLibExtTest.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDateMemNP
