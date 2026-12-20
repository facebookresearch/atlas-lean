/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : ContinuousMultipleChoiceKnapsackInstance) :
    continuousMultipleChoiceKnapsackDec (bitEncode i) = true ↔
      WellFormed i ∧ ContinuousMultipleChoiceKnapsackFeasible i := by
  simp [continuousMultipleChoiceKnapsackDec, bitDecode_bitEncode]

/-- Items are taken fractionally: half of the item of size `2` and value `2` fits size `1` and
reaches value `1`. -/
private theorem half_feasible :
    ContinuousMultipleChoiceKnapsackFeasible (([[(2, 2)]], 1, 1) :
      ContinuousMultipleChoiceKnapsackInstance) :=
  ⟨[(2, 2)], by simp, [1 / 2], rfl, by norm_num, by norm_num, by norm_num⟩

/-- The decision problem accepts half of one item. -/
example : continuousMultipleChoiceKnapsackDec (bitEncode (([[(2, 2)]], 1, 1) :
    ContinuousMultipleChoiceKnapsackInstance)) = true := by
  have hw : WellFormed (([[(2, 2)]], 1, 1) : ContinuousMultipleChoiceKnapsackInstance) := by
    unfold WellFormed; decide
  simp [continuousMultipleChoiceKnapsackDec, bitDecode_bitEncode, hw, half_feasible]

/-- An item of size `2` and value `1` reaches value at most `1 / 2` within size `1`. -/
private theorem low_value_infeasible :
    ¬ ContinuousMultipleChoiceKnapsackFeasible (([[(2, 1)]], 1, 1) :
      ContinuousMultipleChoiceKnapsackInstance) := by
  rintro ⟨choice, hch, r, hr, -, hsize, hval⟩
  rcases hch with _ | ⟨hu, hnil⟩
  cases hnil
  simp only [List.mem_singleton] at hu
  subst hu
  match r, hr with
  | [q], _ =>
    simp at hsize hval
    linarith

/-- The decision problem rejects the well-formed low-value item. -/
example : WellFormed (([[(2, 1)]], 1, 1) : ContinuousMultipleChoiceKnapsackInstance) ∧
    continuousMultipleChoiceKnapsackDec (bitEncode (([[(2, 1)]], 1, 1) :
      ContinuousMultipleChoiceKnapsackInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [continuousMultipleChoiceKnapsackDec, bitDecode_bitEncode, low_value_infeasible]

/-- An item of size `0` is free, so feasibility alone holds. -/
private theorem free_feasible :
    ContinuousMultipleChoiceKnapsackFeasible (([[(1, 1), (0, 5)]], 1, 5) :
      ContinuousMultipleChoiceKnapsackInstance) :=
  ⟨[(0, 5)], by simp, [1], rfl, by norm_num, by norm_num, by norm_num⟩

/-- Well-formedness requires positive sizes, so the decision problem rejects the free item. -/
example : ¬ WellFormed (([[(1, 1), (0, 5)]], 1, 5) : ContinuousMultipleChoiceKnapsackInstance) ∧
    continuousMultipleChoiceKnapsackDec (bitEncode (([[(1, 1), (0, 5)]], 1, 5) :
      ContinuousMultipleChoiceKnapsackInstance)) = false := by
  have hw : ¬ WellFormed (([[(1, 1), (0, 5)]], 1, 5) :
      ContinuousMultipleChoiceKnapsackInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [continuousMultipleChoiceKnapsackDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an empty group, and the size bound `0`. -/
example : ¬ WellFormed (([[]], 1, 1) : ContinuousMultipleChoiceKnapsackInstance) ∧
    ¬ WellFormed (([[(1, 1)]], 0, 1) : ContinuousMultipleChoiceKnapsackInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : continuousMultipleChoiceKnapsackDec [true] = false := by
  have h : bitDecode (α := ContinuousMultipleChoiceKnapsackInstance) [true] = none := rfl
  simp [continuousMultipleChoiceKnapsackDec, h]

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack
