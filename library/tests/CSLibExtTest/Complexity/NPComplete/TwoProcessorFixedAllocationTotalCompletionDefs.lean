/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletionDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit tasks that both need processor `0`; bound `K`. -/
private abbrev twoTasks (K : ℕ) : TwoProcessorFixedAllocationTotalCompletionInstance :=
  ([(1, [0]), (1, [0])], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorFixedAllocationTotalCompletionInstance) :
    twoProcessorFixedAllocationTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorFixedAllocationTotalCompletionFeasible i := by
  simp [twoProcessorFixedAllocationTotalCompletionDec, bitDecode_bitEncode]

/-- Task `0` runs at time `0` and task `1` at time `1`: completion times `1 + 2 = 3`. -/
private theorem twoTasks_three_feasible :
    TwoProcessorFixedAllocationTotalCompletionFeasible (twoTasks 3) :=
  ⟨fun j => j.1, by decide, by decide⟩

/-- Both tasks share processor `0`, so one finishes at time `2` or later. -/
private theorem twoTasks_two_infeasible :
    ¬ TwoProcessorFixedAllocationTotalCompletionFeasible (twoTasks 2) := by
  rintro ⟨s, hdis, hsum⟩
  have h := hdis ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by decide, by decide⟩
  change s 0 + 1 ≤ s 1 ∨ s 1 + 1 ≤ s 0 at h
  change ∑ j : Fin 2, (s j + ((twoTasks 2).1.get j).1) ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change s 0 + 1 + (s 1 + 1) ≤ 2 at hsum
  omega

/-- A task needing both processors conflicts with a task on processor `1`, so they cannot both
finish at time `1`; two tasks on different processors can. -/
example : ¬ TwoProcessorFixedAllocationTotalCompletionFeasible ([(1, [0, 1]), (1, [1])], 2) ∧
    TwoProcessorFixedAllocationTotalCompletionFeasible ([(1, [0]), (1, [1])], 2) := by
  refine ⟨?_, ⟨fun _ => 0, by decide, by decide⟩⟩
  rintro ⟨s, hdis, hsum⟩
  have h := hdis ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨1, by decide, by decide⟩
  change s 0 + 1 ≤ s 1 ∨ s 1 + 1 ≤ s 0 at h
  change ∑ j : Fin 2, (s j + (([(1, [0, 1]), (1, [1])] : List (ℕ × List ℕ)).get j).1) ≤ 2
    at hsum
  rw [Fin.sum_univ_two] at hsum
  change s 0 + 1 + (s 1 + 1) ≤ 2 at hsum
  omega

/-- The decision problem accepts the encoding of `twoTasks 3`. -/
example : twoProcessorFixedAllocationTotalCompletionDec (bitEncode (twoTasks 3)) = true := by
  have hw : WellFormed (twoTasks 3) := by unfold WellFormed; decide
  simp [twoProcessorFixedAllocationTotalCompletionDec, bitDecode_bitEncode, hw,
    twoTasks_three_feasible]

/-- It rejects the encoding of the well-formed instance `twoTasks 2`. -/
example : WellFormed (twoTasks 2) ∧
    twoProcessorFixedAllocationTotalCompletionDec (bitEncode (twoTasks 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoProcessorFixedAllocationTotalCompletionDec, bitDecode_bitEncode,
    twoTasks_two_infeasible]

/-- Malformed but feasible: a task on processor `2` completes at time `1`, and the decision
problem rejects it only through `WellFormed`. -/
example : TwoProcessorFixedAllocationTotalCompletionFeasible ([(1, [2])], 1) ∧
    twoProcessorFixedAllocationTotalCompletionDec (bitEncode
      (([(1, [2])], 1) : TwoProcessorFixedAllocationTotalCompletionInstance)) = false := by
  have hw : ¬ WellFormed
      (([(1, [2])], 1) : TwoProcessorFixedAllocationTotalCompletionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide⟩, ?_⟩
  simp [twoProcessorFixedAllocationTotalCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: a zero processing time, an empty processor set, or a repeated processor. -/
example : ¬ WellFormed (([(0, [0])], 1) : TwoProcessorFixedAllocationTotalCompletionInstance) ∧
    ¬ WellFormed (([(1, [])], 1) : TwoProcessorFixedAllocationTotalCompletionInstance) ∧
    ¬ WellFormed (([(1, [1, 1])], 1) : TwoProcessorFixedAllocationTotalCompletionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorFixedAllocationTotalCompletionDec [true] = false := by
  have h : bitDecode (α := TwoProcessorFixedAllocationTotalCompletionInstance) [true] = none :=
    rfl
  simp [twoProcessorFixedAllocationTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion
