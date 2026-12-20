/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DiscreteTimeCostTradeoffHardness
import CSLibExt.Computability.Complexity.Karp.Partition

/-! # Tests of the reduction to discrete time-cost tradeoff -/

namespace CSLibExtTest.Complexity.NPComplete.DiscreteTimeCostTradeoffHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DiscreteTimeCostTradeoff
open MetaMathlibExt.Complexity.NPComplete.Partition

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec discreteTimeCostTradeoffDec :=
  satDec_polyManyOneRed_discreteTimeCostTradeoff

-- A zero weight gives a singleton menu; repeated weights remain separate activities.
example : fromPartition (bitEncode ([0, 1, 1] : List ℕ)) =
    bitEncode ((3, [(1, 2), (0, 1)], [[(0, 0)], [(0, 2), (2, 0)], [(0, 2), (2, 0)]], 2, 2) :
      DiscreteTimeCostTradeoffInstance) := by
  rw [fromPartition, bitDecode_bitEncode]
  rfl

-- The empty list is a yes-instance, whereas an incomplete first frame must reject.
example : discreteTimeCostTradeoffDec (fromPartition []) = true := by
  rw [← fromPartition_correct]
  change partitionDec (bitEncode ([] : List ℕ)) = true
  exact (partitionDec_bitEncode []).mpr ⟨[], .slnil, rfl⟩

example : fromPartition [true] = [] := by decide

example : discreteTimeCostTradeoffDec (fromPartition [true]) = false := by
  rw [← fromPartition_correct]
  rfl

-- An odd total cannot be split, even though one could finish on time by paying the whole cost.
example : discreteTimeCostTradeoffDec (fromPartition (bitEncode ([1] : List ℕ))) = false := by
  rw [← fromPartition_correct, Bool.eq_false_iff, ne_eq, partitionDec_bitEncode]
  rintro ⟨r, _, he⟩
  simp only [List.sum_cons, List.sum_nil] at he
  omega

end CSLibExtTest.Complexity.NPComplete.DiscreteTimeCostTradeoffHardness
