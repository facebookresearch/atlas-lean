/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanMemNP

/-!
# Tests for the two-processor unit-time job shop verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespan
open MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan
  (UnitMultiPurposeJobShopInstance IsMPMInstance)

example : unitMultiprocessorTaskJobShopMakespanDec ∈ Cslib.Complexity.NP :=
  unitMultiprocessorTaskJobShopMakespan_mem_NP

private theorem accepts (i : UnitMultiPurposeJobShopInstance) (C : Certificate) :
    verify (bitEncode i, bitEncode C) = true ↔
      (WellFormed i ∧ C.map (List.map Prod.snd) = i.2.1) ∧ Fits i.2.2 C := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  exact check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)

-- Parallel first tasks; the second task of the first job occupies both processors.
private abbrev shop : UnitMultiPurposeJobShopInstance := (2, [[[1], [1, 2]], [[2]]], 2)

example : verify (bitEncode shop,
    bitEncode ([[(0, [1]), (1, [1, 2])], [(0, [2])]] : Certificate)) = true := by
  rw [accepts]
  unfold WellFormed IsMPMInstance Fits
  decide

-- The two tasks at time 1 conflict on processor 2 alone.
example : verify (bitEncode shop,
    bitEncode ([[(0, [1]), (1, [1, 2])], [(1, [2])]] : Certificate)) = false := by
  rw [← Bool.not_eq_true, accepts]
  unfold WellFormed IsMPMInstance Fits
  decide

-- A certificate cannot remove that requirement to make a collision disappear.
example : verify (bitEncode shop,
    bitEncode ([[(0, [1]), (1, [1])], [(1, [2])]] : Certificate)) = false := by
  rw [← Bool.not_eq_true, accepts]
  unfold WellFormed IsMPMInstance Fits
  decide

-- Reversing a job violates precedence even if no two tasks use the same slot.
example : verify (bitEncode ((2, [[[1], [2]]], 2) : UnitMultiPurposeJobShopInstance),
    bitEncode ([[(1, [1]), (0, [2])]] : Certificate)) = false := by
  rw [← Bool.not_eq_true, accepts]
  unfold WellFormed IsMPMInstance Fits
  decide

-- Identical jobs in nonadjacent positions are distinct, so sharing a slot is forbidden.
example : verify (bitEncode ((2, [[[1]], [[2]], [[1]]], 2) : UnitMultiPurposeJobShopInstance),
    bitEncode ([[(0, [1])], [(0, [2])], [(0, [1])]] : Certificate)) = false := by
  rw [← Bool.not_eq_true, accepts]
  unfold WellFormed IsMPMInstance Fits
  decide

-- No collision, but starting at the bound is too late.
example : verify (bitEncode shop,
    bitEncode ([[(0, [1]), (1, [1, 2])], [(2, [2])]] : Certificate)) = false := by
  rw [← Bool.not_eq_true, accepts]
  unfold WellFormed IsMPMInstance Fits
  decide

-- A truncated certificate does not decode.
example : verify (bitEncode shop, [true]) = false := by
  have h : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanMemNP
