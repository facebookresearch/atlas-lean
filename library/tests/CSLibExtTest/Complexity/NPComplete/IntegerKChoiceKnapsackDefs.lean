/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegerKChoiceKnapsackDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.IntegerKChoiceKnapsack

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : IntegerKChoiceKnapsackInstance) :
    integerKChoiceKnapsackDec (bitEncode i) = true ↔
      WellFormed i ∧ IntegerKChoiceKnapsackFeasible i := by
  simp [integerKChoiceKnapsackDec, bitDecode_bitEncode]

/-- One column, one row with size `2` and value `1`, capacity `b`, and bound `1`. -/
private abbrev oneRow (b : ℕ) : IntegerKChoiceKnapsackInstance := (1, [[(2, 1)]], b, 1)

/-- With capacity `2` one copy of the item fits. -/
private theorem oneRow_two_feasible : IntegerKChoiceKnapsackFeasible (oneRow 2) :=
  ⟨fun _ => 0, fun _ => 1, by decide, by decide⟩

/-- With capacity `1` no copy fits, so the value stays `0 < 1`. -/
private theorem oneRow_one_infeasible : ¬ IntegerKChoiceKnapsackFeasible (oneRow 1) := by
  rintro ⟨f, x, h1, h2⟩
  change ∑ r : Fin 1, (entry (oneRow 1) r (f r)).1 * x r ≤ 1 at h1
  change 1 ≤ ∑ r : Fin 1, (entry (oneRow 1) r (f r)).2 * x r at h2
  rw [Fin.sum_univ_one] at h1 h2
  have hf : f 0 = 0 := Subsingleton.elim _ _
  rw [hf] at h1 h2
  change 2 * x 0 ≤ 1 at h1
  change 1 ≤ 1 * x 0 at h2
  omega

/-- The decision problem accepts the encoding of `oneRow 2`. -/
example : integerKChoiceKnapsackDec (bitEncode (oneRow 2)) = true := by
  have hw : WellFormed (oneRow 2) := by unfold WellFormed; decide
  simp [integerKChoiceKnapsackDec, bitDecode_bitEncode, hw, oneRow_two_feasible]

/-- It rejects the encoding of the well-formed instance `oneRow 1`. -/
example : WellFormed (oneRow 1) ∧ integerKChoiceKnapsackDec (bitEncode (oneRow 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [integerKChoiceKnapsackDec, bitDecode_bitEncode, oneRow_one_infeasible]

/-- Malformed: a row of two entries with `k = 1`. The feasibility predicate reads only the
first column and accepts the instance. -/
example : IntegerKChoiceKnapsackFeasible (1, [[(1, 1), (5, 5)]], 1, 1) ∧
    ¬ WellFormed ((1, [[(1, 1), (5, 5)]], 1, 1) : IntegerKChoiceKnapsackInstance) ∧
    integerKChoiceKnapsackDec
      (bitEncode ((1, [[(1, 1), (5, 5)]], 1, 1) : IntegerKChoiceKnapsackInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[(1, 1), (5, 5)]], 1, 1) : IntegerKChoiceKnapsackInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 1, by decide, by decide⟩, hw, ?_⟩
  simp [integerKChoiceKnapsackDec, bitDecode_bitEncode, hw]

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed ((1, [[(2, 1)]], 1, 0) : IntegerKChoiceKnapsackInstance) := by
  unfold WellFormed; decide

/-- Convention: a missing entry of a short row reads as `(0, 0)` (`getD`). -/
example : entry ((2, [[(1, 1)]], 0, 1) : IntegerKChoiceKnapsackInstance) 0 1 = (0, 0) := rfl

/-- Each row picks one column: with two columns `(2, 1)` and `(1, 1)` and capacity `1`, the
second column gives value `1`. -/
example : IntegerKChoiceKnapsackFeasible (2, [[(2, 1), (1, 1)]], 1, 1) :=
  ⟨fun _ => 1, fun _ => 1, by decide, by decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : integerKChoiceKnapsackDec [true] = false := by
  have h : bitDecode (α := IntegerKChoiceKnapsackInstance) [true] = none := rfl
  simp [integerKChoiceKnapsackDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntegerKChoiceKnapsack
