/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespanHardness

/-! # Tests for the reduction to three-processor parallel task scheduling -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespan
open MetaMathlibExt.Complexity.NPComplete.Partition

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec threeProcessorParallelTaskMakespanDec :=
  satDec_polyManyOneRed_threeProcessorParallelTaskMakespan

-- Weights [1, 0, 2, 1]: reserve the full deadline, omit zero and keep both copies of length two.
example : schedule (bitEncode ([4, 2, 0, 4, 2] : List ℕ)) =
    bitEncode (([(4, 1), (2, 1), (4, 1), (2, 1)], 4) :
      ThreeProcessorParallelTaskMakespanInstance) := by
  rw [schedule, taskFrames_encode, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons,
    Cslib.Complexity.PolynomialEncoding.StreamScan.field_delimit]
  rfl

-- Zero total: the extra task disappears too.
example : schedule (bitEncode ([0, 0, 0] : List ℕ)) =
    bitEncode (([], 0) : ThreeProcessorParallelTaskMakespanInstance) := by
  rw [schedule, taskFrames_encode, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons,
    Cslib.Complexity.PolynomialEncoding.StreamScan.field_delimit]
  rfl

-- The empty SUBSET-SUM string has no target. Its fallback singleton cannot be partitioned.
example : threeProcessorParallelTaskMakespanDec
    (schedule (reduceToSubsetSum (reduceFromSubsetSum []))) = false := by
  have hbad : reduceFromSubsetSum [] = bitEncode ([1] : List ℕ) := rfl
  rw [hbad, ← schedule_correct, Bool.eq_false_iff, ne_eq, partitionDec_bitEncode]
  rintro ⟨s, _, h⟩
  simp only [List.sum_cons, List.sum_nil] at h
  omega

#print axioms satDec_polyManyOneRed_threeProcessorParallelTaskMakespan
