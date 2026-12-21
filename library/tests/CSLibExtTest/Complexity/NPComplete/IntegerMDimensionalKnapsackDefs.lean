/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegerMDimensionalKnapsackDefs

namespace MetaMathlibExt.Complexity.NPComplete.IntegerMDimensionalKnapsack

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For every `m`, the decision problem accepts an encoding exactly when the instance is well
formed for `m` and feasible. -/
example (m : ℕ) (i : IntegerMDimensionalKnapsackInstance) :
    integerMDimensionalKnapsackDec m (bitEncode i) = true ↔
      WellFormed m i ∧ IntegerMDimensionalKnapsackFeasible i := by
  simp [integerMDimensionalKnapsackDec, bitDecode_bitEncode]

/-- One column `(2)` of value `1`, the vector `b = (b₀)`, and the bound `1`. -/
private abbrev oneCol (b₀ : ℕ) : IntegerMDimensionalKnapsackInstance := ([([2], 1)], [b₀], 1)

/-- With `b = (2)` one copy fits. -/
private theorem oneCol_two_feasible : IntegerMDimensionalKnapsackFeasible (oneCol 2) :=
  ⟨fun _ => 1, by decide, by decide⟩

/-- With `b = (1)` no copy fits, so the value stays `0 < 1`. -/
private theorem oneCol_one_infeasible : ¬ IntegerMDimensionalKnapsackFeasible (oneCol 1) := by
  rintro ⟨x, hr, hk⟩
  have h1 := hr 0
  simp only at h1 hk
  change 2 * x 0 ≤ 1 at h1
  change 1 ≤ 1 * x 0 at hk
  omega

/-- The decision problem for `m = 1` accepts the encoding of `oneCol 2`. -/
example : integerMDimensionalKnapsackDec 1 (bitEncode (oneCol 2)) = true := by
  have hw : WellFormed 1 (oneCol 2) := by unfold WellFormed; decide
  simp [integerMDimensionalKnapsackDec, bitDecode_bitEncode, hw, oneCol_two_feasible]

/-- It rejects the encoding of the well-formed instance `oneCol 1`. -/
example : WellFormed 1 (oneCol 1) ∧
    integerMDimensionalKnapsackDec 1 (bitEncode (oneCol 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [integerMDimensionalKnapsackDec, bitDecode_bitEncode, oneCol_one_infeasible]

/-- The dimension is a parameter of the problem: the feasibility predicate does not read `m`,
and the problem for `m = 2` rejects the feasible one-dimensional instance `oneCol 2`. -/
example : ¬ WellFormed 2 (oneCol 2) ∧
    integerMDimensionalKnapsackDec 2 (bitEncode (oneCol 2)) = false := by
  have hw : ¬ WellFormed 2 (oneCol 2) := by unfold WellFormed; decide
  exact ⟨hw, by simp [integerMDimensionalKnapsackDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an empty column. Its missing entry reads as `0` (`getD`), so the feasibility
predicate alone accepts the instance. -/
example : IntegerMDimensionalKnapsackFeasible ([([], 1)], [0], 1) ∧
    ¬ WellFormed 1 (([([], 1)], [0], 1) : IntegerMDimensionalKnapsackInstance) ∧
    integerMDimensionalKnapsackDec 1
      (bitEncode (([([], 1)], [0], 1) : IntegerMDimensionalKnapsackInstance)) = false := by
  have hw : ¬ WellFormed 1 (([([], 1)], [0], 1) : IntegerMDimensionalKnapsackInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨fun _ => 1, by decide, by decide⟩, hw,
    by simp [integerMDimensionalKnapsackDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed 1 (([([2], 1)], [2], 0) : IntegerMDimensionalKnapsackInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (m : ℕ) : integerMDimensionalKnapsackDec m [true] = false := by
  have h : bitDecode (α := IntegerMDimensionalKnapsackInstance) [true] = none := rfl
  simp [integerMDimensionalKnapsackDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntegerMDimensionalKnapsack
