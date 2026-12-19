/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolationDefs

namespace MetaMathlibExt.Complexity.NPComplete.BoyceCoddNormalFormViolation

open PrimeAttributeName (attrs deps)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BoyceCoddNormalFormViolationInstance) :
    boyceCoddNormalFormViolationDec (bitEncode i) = true ↔
      WellFormed i ∧ BoyceCoddNormalFormViolationFeasible i := by
  simp [boyceCoddNormalFormViolationDec, bitDecode_bitEncode]

/-- `attrs` keeps only the names below `n`: `5` is dropped on two attributes. -/
example : attrs 2 [0, 5] = {0} := by decide

/-- Under `0 → 1 → 2` on `{0, 1, 2}`, the dependency `1 → 2` has a non-superkey on its left, so
the scheme violates BCNF and the decision problem accepts it. -/
example : boyceCoddNormalFormViolationDec (bitEncode ((3, [([0], [1]), ([1], [2])], [0, 1, 2]) :
    BoyceCoddNormalFormViolationInstance)) = true :=
  (dec_bitEncode _).2 (by unfold WellFormed BoyceCoddNormalFormViolationFeasible; decide)

/-- Under `0 → 1` on `{0, 1}` the only nontrivial dependency has the key `{0}` on its left: the
scheme is in BCNF and the decision problem rejects it. -/
example : WellFormed ((2, [([0], [1])], [0, 1]) : BoyceCoddNormalFormViolationInstance) ∧
    boyceCoddNormalFormViolationDec (bitEncode ((2, [([0], [1])], [0, 1]) :
      BoyceCoddNormalFormViolationInstance)) = false := by
  have h : ¬ BoyceCoddNormalFormViolationFeasible
      ((2, [([0], [1])], [0, 1]) : BoyceCoddNormalFormViolationInstance) := by
    unfold BoyceCoddNormalFormViolationFeasible; decide
  exact ⟨by unfold WellFormed; decide,
    by simp [boyceCoddNormalFormViolationDec, bitDecode_bitEncode, h]⟩

/-- The scheme is the listed subset: restricted to `{1, 2}`, `1 → 2` has the key `{1}`, so the
same dependencies are in BCNF there. -/
example : ¬ BoyceCoddNormalFormViolationFeasible ((3, [([0], [1]), ([1], [2])], [1, 2]) :
    BoyceCoddNormalFormViolationInstance) := by
  unfold BoyceCoddNormalFormViolationFeasible; decide

/-- A scheme naming the attribute `5` is malformed; `attrs` drops it, so the violation still
holds. -/
example : BoyceCoddNormalFormViolationFeasible ((3, [([0], [1]), ([1], [2])], [0, 1, 2, 5]) :
      BoyceCoddNormalFormViolationInstance) ∧
    boyceCoddNormalFormViolationDec (bitEncode ((3, [([0], [1]), ([1], [2])], [0, 1, 2, 5]) :
      BoyceCoddNormalFormViolationInstance)) = false := by
  have hw : ¬ WellFormed ((3, [([0], [1]), ([1], [2])], [0, 1, 2, 5]) :
      BoyceCoddNormalFormViolationInstance) := by
    unfold WellFormed; decide
  exact ⟨by unfold BoyceCoddNormalFormViolationFeasible; decide,
    by simp [boyceCoddNormalFormViolationDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a dependency naming an attribute out of range. -/
example : ¬ WellFormed ((2, [([0], [2])], [0, 1]) : BoyceCoddNormalFormViolationInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : boyceCoddNormalFormViolationDec [true] = false := by
  have h : bitDecode (α := BoyceCoddNormalFormViolationInstance) [true] = none := rfl
  simp [boyceCoddNormalFormViolationDec, h]

end MetaMathlibExt.Complexity.NPComplete.BoyceCoddNormalFormViolation
