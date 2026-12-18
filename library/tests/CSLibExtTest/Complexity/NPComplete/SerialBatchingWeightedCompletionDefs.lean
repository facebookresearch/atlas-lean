/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SerialBatchingWeightedCompletionInstance) :
    serialBatchingWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ SerialBatchingWeightedCompletionFeasible i := by
  simp [serialBatchingWeightedCompletionDec, bitDecode_bitEncode]

/-- Set-up time `1`, one job of processing time `1` and weight `1`, and the bound `K`. -/
private abbrev oneJob (K : ℕ) : SerialBatchingWeightedCompletionInstance := (1, [(1, 1)], K)

/-- The job's batch completes at `2`. -/
private theorem oneJob_two_feasible : SerialBatchingWeightedCompletionFeasible (oneJob 2) :=
  ⟨fun _ => 0, fun _ => 0, by unfold IsBatchSchedule batchCompletion proc; decide,
    by unfold completion batchCompletion proc weight; decide⟩

/-- Every batch completes at `2` or later, above the bound `1`. -/
private theorem oneJob_one_infeasible : ¬ SerialBatchingWeightedCompletionFeasible (oneJob 1) := by
  rintro ⟨b, S, -, hs⟩
  have h1 := (Finset.single_le_sum
    (f := fun j => weight (oneJob 1) j * completion (oneJob 1) b S j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans hs
  have h2 := Finset.single_le_sum (f := fun j => proc (oneJob 1) j)
    (fun _ _ => Nat.zero_le _)
    (show (0 : Fin (numJobs (oneJob 1))) ∈ Finset.univ.filter (fun j => b j = b 0) by simp)
  change 1 * (S (b 0) + 1 + ∑ j ∈ Finset.univ.filter (fun j => b j = b 0), proc (oneJob 1) j) ≤ 1
    at h1
  change 1 ≤ ∑ j ∈ Finset.univ.filter (fun j => b j = b 0), proc (oneJob 1) j at h2
  omega

/-- The decision problem accepts the encoding of `oneJob 2`. -/
example : serialBatchingWeightedCompletionDec (bitEncode (oneJob 2)) = true := by
  have hw : WellFormed (oneJob 2) := by unfold WellFormed; decide
  simp [serialBatchingWeightedCompletionDec, bitDecode_bitEncode, hw, oneJob_two_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob 1`. -/
example : WellFormed (oneJob 1) ∧
    serialBatchingWeightedCompletionDec (bitEncode (oneJob 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [serialBatchingWeightedCompletionDec, bitDecode_bitEncode, oneJob_one_infeasible]

/-- With set-up time `2`, two unit jobs in one batch both complete at `4` (total `8`), less than
in two batches (`3 + 6`). -/
example : SerialBatchingWeightedCompletionFeasible (2, [(1, 1), (1, 1)], 8) ∧
    ¬ ∑ j, weight (2, [(1, 1), (1, 1)], 8) j *
      completion (2, [(1, 1), (1, 1)], 8) ![0, 1] (fun k => 3 * k) j ≤ 8 := by
  refine ⟨⟨fun _ => 0, fun _ => 0, by unfold IsBatchSchedule batchCompletion proc; decide,
    by unfold completion batchCompletion proc weight; decide⟩, ?_⟩
  unfold completion batchCompletion proc weight; decide

/-- Malformed: set-up time `0`. The feasibility predicate alone accepts the bound `1`. -/
example : SerialBatchingWeightedCompletionFeasible (0, [(1, 1)], 1) ∧
    ¬ WellFormed ((0, [(1, 1)], 1) : SerialBatchingWeightedCompletionInstance) ∧
    serialBatchingWeightedCompletionDec
      (bitEncode ((0, [(1, 1)], 1) : SerialBatchingWeightedCompletionInstance)) = false := by
  have hw : ¬ WellFormed ((0, [(1, 1)], 1) : SerialBatchingWeightedCompletionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, by unfold IsBatchSchedule batchCompletion proc; decide,
    by unfold completion batchCompletion proc weight; decide⟩, hw, ?_⟩
  simp [serialBatchingWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : serialBatchingWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := SerialBatchingWeightedCompletionInstance) [true] = none := rfl
  simp [serialBatchingWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion
