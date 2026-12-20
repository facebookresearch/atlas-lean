/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SerialBatchingTotalTardinessInstance) :
    serialBatchingTotalTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ SerialBatchingTotalTardinessFeasible i := by
  simp [serialBatchingTotalTardinessDec, bitDecode_bitEncode]

/-- Set-up time `1`, one job of processing time `1` due at `d`, and the bound `0`. -/
private abbrev oneJob (d : ℕ) : SerialBatchingTotalTardinessInstance := (1, [(1, d)], 0)

/-- The job's batch completes at `2`, its due date. -/
private theorem oneJob_two_feasible : SerialBatchingTotalTardinessFeasible (oneJob 2) :=
  ⟨fun _ => 0, fun _ => 0, by unfold IsBatchSchedule batchCompletion proc; decide,
    by unfold completion batchCompletion proc due; decide⟩

/-- Every batch completes at `2` or later, after the due date `1`. -/
private theorem oneJob_one_infeasible : ¬ SerialBatchingTotalTardinessFeasible (oneJob 1) := by
  rintro ⟨b, S, -, hs⟩
  have h1 := (Finset.single_le_sum (f := fun j => completion (oneJob 1) b S j - due (oneJob 1) j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans hs
  have h2 := Finset.single_le_sum (f := fun j => proc (oneJob 1) j)
    (fun _ _ => Nat.zero_le _)
    (show (0 : Fin (numJobs (oneJob 1))) ∈ Finset.univ.filter (fun j => b j = b 0) by simp)
  change S (b 0) + 1 + ∑ j ∈ Finset.univ.filter (fun j => b j = b 0), proc (oneJob 1) j - 1 ≤ 0
    at h1
  change 1 ≤ ∑ j ∈ Finset.univ.filter (fun j => b j = b 0), proc (oneJob 1) j at h2
  omega

/-- The decision problem accepts the encoding of `oneJob 2`. -/
example : serialBatchingTotalTardinessDec (bitEncode (oneJob 2)) = true := by
  have hw : WellFormed (oneJob 2) := by unfold WellFormed; decide
  simp [serialBatchingTotalTardinessDec, bitDecode_bitEncode, hw, oneJob_two_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob 1`. -/
example : WellFormed (oneJob 1) ∧
    serialBatchingTotalTardinessDec (bitEncode (oneJob 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [serialBatchingTotalTardinessDec, bitDecode_bitEncode, oneJob_one_infeasible]

/-- Tardiness is truncated: a job completing at `2` with due date `5` contributes `0`. -/
example : SerialBatchingTotalTardinessFeasible (oneJob 5) :=
  ⟨fun _ => 0, fun _ => 0, by unfold IsBatchSchedule batchCompletion proc; decide,
    by unfold completion batchCompletion proc due; decide⟩

/-- Batch `1` may start only after batch `0` completes. -/
example : ¬ IsBatchSchedule (1, [(1, 0), (1, 0)], 9) ![0, 1] (fun _ => 0) := by
  unfold IsBatchSchedule batchCompletion proc; decide

/-- Malformed: set-up time `0`. The feasibility predicate alone accepts the job due at `1`. -/
example : SerialBatchingTotalTardinessFeasible (0, [(1, 1)], 0) ∧
    ¬ WellFormed ((0, [(1, 1)], 0) : SerialBatchingTotalTardinessInstance) ∧
    serialBatchingTotalTardinessDec
      (bitEncode ((0, [(1, 1)], 0) : SerialBatchingTotalTardinessInstance)) = false := by
  have hw : ¬ WellFormed ((0, [(1, 1)], 0) : SerialBatchingTotalTardinessInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, by unfold IsBatchSchedule batchCompletion proc; decide,
    by unfold completion batchCompletion proc due; decide⟩, hw, ?_⟩
  simp [serialBatchingTotalTardinessDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : serialBatchingTotalTardinessDec [true] = false := by
  have h : bitDecode (α := SerialBatchingTotalTardinessInstance) [true] = none := rfl
  simp [serialBatchingTotalTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness
