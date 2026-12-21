/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBufferHardness
import CSLibExt.Computability.Complexity.Karp.Partition

/-! # Tests for the reduction to a two-processor flow shop with bounded buffer -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec twoProcessorFlowShopBoundedBufferDec :=
  satDec_polyManyOneRed_twoProcessorFlowShopBoundedBuffer

-- With an empty input each batch has one job and no waiting room is needed.
example : convert (bitEncode ([] : List ℕ)) =
    bitEncode (([(1, 8), (1, 8), (8, 1), (8, 1)], 19, 0) :
      TwoProcessorFlowShopBoundedBufferInstance) := by
  have he : pad (bitEncode ([] : List ℕ)) = bitEncode ([0, 0] : List ℕ) := by
    rw [pad, copies_encode]; rfl
  rw [convert, he, Scale.scale, Scale.stretch_encode, assemble_encode]
  apply congrArg bitEncode
  decide

-- A zero and two equal positive entries admit a partition.
example :
    twoProcessorFlowShopBoundedBufferDec (convert (bitEncode ([0, 2, 2] : List ℕ))) = true := by
  rw [← convert_correct, Partition.partitionDec_bitEncode]
  exact ⟨[2], by simp, rfl⟩

-- The singleton used to reject malformed SUBSET-SUM inputs cannot be split.
example : twoProcessorFlowShopBoundedBufferDec (convert (bitEncode ([1] : List ℕ))) = false := by
  rw [← convert_correct, Bool.eq_false_iff, ne_eq, Partition.partitionDec_bitEncode]
  rintro ⟨s, _, hs⟩
  simp only [List.sum_singleton] at hs
  omega

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer
