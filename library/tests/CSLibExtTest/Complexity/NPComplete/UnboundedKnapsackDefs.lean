/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnboundedKnapsackDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is feasibility: there is no well-formedness
condition. -/
example (i : UnboundedKnapsackInstance) :
    unboundedKnapsackDec (bitEncode i) = true ↔ UnboundedKnapsackFeasible i := by
  simp [unboundedKnapsackDec, bitDecode_bitEncode]

/-- Two copies of the item of weight `2` and value `3` fit capacity `5` and reach value `6`. -/
example : unboundedKnapsackDec (bitEncode (([(2, 3)], 5, 6) : UnboundedKnapsackInstance)) =
    true := by
  have hf : UnboundedKnapsackFeasible ([(2, 3)], 5, 6) := ⟨[2], rfl, by decide, by decide⟩
  simp [unboundedKnapsackDec, bitDecode_bitEncode, hf]

/-- With capacity `3` at most one copy fits, of value `3 < 6`. -/
private theorem small_infeasible : ¬ UnboundedKnapsackFeasible ([(2, 3)], 3, 6) := by
  rintro ⟨mult, -, hw, hv⟩
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Finset.sum_range_one,
    List.getD_cons_zero] at hw hv
  omega

/-- The decision problem rejects `([(2, 3)], 3, 6)`. -/
example : unboundedKnapsackDec (bitEncode (([(2, 3)], 3, 6) : UnboundedKnapsackInstance)) =
    false := by
  simp [unboundedKnapsackDec, bitDecode_bitEncode, small_infeasible]

/-- With no well-formedness condition, an item of weight `0` is allowed and reaches any value
within capacity `0`. -/
example : unboundedKnapsackDec (bitEncode (([(0, 1)], 0, 100) : UnboundedKnapsackInstance)) =
    true := by
  have hf : UnboundedKnapsackFeasible ([(0, 1)], 0, 100) := ⟨[100], rfl, by decide, by decide⟩
  simp [unboundedKnapsackDec, bitDecode_bitEncode, hf]

/-- The target value `0` is met by taking nothing. -/
example : UnboundedKnapsackFeasible ([(5, 5)], 0, 0) := ⟨[0], rfl, by decide, by decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unboundedKnapsackDec [true] = false := by
  have h : bitDecode (α := UnboundedKnapsackInstance) [true] = none := rfl
  simp [unboundedKnapsackDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnboundedKnapsack
