/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.VectorBinPackingHardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete

namespace MetaMathlibExt.Complexity.NPComplete.VectorBinPacking

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec vectorBinPackingDec :=
  satDec_polyManyOneRed_vectorBinPacking

-- Malformed framing must not be confused with an empty list.
example : reduce [true] = [] := by decide

-- A zero total gives a valid empty packing rather than zero denominators.
example : reduce (bitEncode ([0, 0] : List ℕ)) =
    bitEncode ((2, [], 2) : VectorBinPackingInstance) := by decide

-- Equal occurrences remain separate. Both unit vectors fit, one in each bin.
example : reduce (bitEncode ([1, 1] : List ℕ)) =
    bitEncode ((2, [[(2, 2), (0, 1)], [(2, 2), (0, 1)]], 2) : VectorBinPackingInstance) := by
  decide

-- The noncanonical payload `[false]` decodes as two, not zero.
example : reduce (delimit [false]) =
    bitEncode ((2, [[(4, 2), (0, 1)]], 2) : VectorBinPackingInstance) := by decide

-- A single positive entry produces a coordinate above one and is rejected.
example : vectorBinPackingDec (reduce (bitEncode ([1] : List ℕ))) = false := by
  rw [← reduce_correct, Bool.eq_false_iff, Ne, Partition.partitionDec_bitEncode]
  rintro ⟨s, _, h⟩
  simp only [List.sum_cons, List.sum_nil] at h
  omega

end MetaMathlibExt.Complexity.NPComplete.VectorBinPacking
