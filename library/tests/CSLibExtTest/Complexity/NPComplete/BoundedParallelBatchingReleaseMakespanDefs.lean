/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespanDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespan

open BoundedParallelBatchingReleaseCompletion
  (BoundedParallelBatchingReleaseCompletionInstance numJobs proc release IsBatchSequence
    completion WellFormed batchLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Batch capacity `1` and two unit jobs released at `0`; makespan bound `K`. -/
private abbrev twoJobs (K : ℕ) : BoundedParallelBatchingReleaseCompletionInstance :=
  (1, [(1, 0), (1, 0)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : BoundedParallelBatchingReleaseCompletionInstance) :
    boundedParallelBatchingReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ BoundedParallelBatchingReleaseMakespanFeasible i := by
  simp [boundedParallelBatchingReleaseMakespanDec, bitDecode_bitEncode]

/-- A job's processing time is at most the length of its batch. -/
private theorem le_batchLength {n : ℕ} (p : Fin n → ℕ) (B : Fin n → ℕ) (j : Fin n) :
    p j ≤ batchLength p B (B j) :=
  Finset.le_sup (f := p) (by simp)

/-- Job `j` in batch `j`, started at `j`: the last job completes at `2`. -/
private theorem twoJobs_two_feasible :
    BoundedParallelBatchingReleaseMakespanFeasible (twoJobs 2) := by
  refine ⟨fun j => j.1, fun k => k, by unfold IsBatchSequence; decide, fun k => ?_, by decide,
    by decide⟩
  by_cases hk : k < 2
  · interval_cases k <;> decide
  · rw [Finset.filter_false_of_mem fun j _ => by
      have hj : j.1 < 2 := j.2; dsimp only; omega]
    simp

/-- Capacity `1` puts the jobs in different batches, one after the other, so one completes at
`2` or later, over the bound `1`. -/
private theorem twoJobs_one_infeasible :
    ¬ BoundedParallelBatchingReleaseMakespanFeasible (twoJobs 1) := by
  rintro ⟨B, S, hseq, hcap, -, hK⟩
  have hne : B 0 ≠ B 1 := fun h =>
    absurd (Finset.card_le_one.mp (hcap (B 0)) 0 (by simp) 1 (by simp [h])) (by decide)
  have l0 : 1 ≤ batchLength (proc (twoJobs 1)) B (B 0) :=
    le_batchLength (proc (twoJobs 1)) B 0
  have l1 : 1 ≤ batchLength (proc (twoJobs 1)) B (B 1) :=
    le_batchLength (proc (twoJobs 1)) B 1
  have k0 := hK 0
  have k1 := hK 1
  unfold completion at k0 k1
  change _ ≤ 1 at k0
  change _ ≤ 1 at k1
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hseq 0 1 h
    omega
  · have := hseq 1 0 h
    omega

/-- A batch cannot start before the release date of any of its jobs: released at `1`, a unit
job completes at `2`, over the bound `1`. -/
example : ¬ BoundedParallelBatchingReleaseMakespanFeasible (1, [(1, 1)], 1) := by
  rintro ⟨B, S, -, -, hr, hK⟩
  have r := hr 0
  have l : 1 ≤ batchLength (proc (1, [(1, 1)], 1)) B (B 0) :=
    le_batchLength (proc (1, [(1, 1)], 1)) B 0
  have k := hK 0
  unfold completion at k
  change 1 ≤ S (B 0) at r
  change _ ≤ 1 at k
  omega

/-- The decision problem accepts the encoding of `twoJobs 2`. -/
example : boundedParallelBatchingReleaseMakespanDec (bitEncode (twoJobs 2)) = true := by
  have hw : WellFormed (twoJobs 2) := by
    unfold BoundedParallelBatchingReleaseCompletion.WellFormed; decide
  simp [boundedParallelBatchingReleaseMakespanDec, bitDecode_bitEncode, hw, twoJobs_two_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 1`. -/
example : WellFormed (twoJobs 1) ∧
    boundedParallelBatchingReleaseMakespanDec (bitEncode (twoJobs 1)) = false := by
  refine ⟨by unfold BoundedParallelBatchingReleaseCompletion.WellFormed; decide, ?_⟩
  simp [boundedParallelBatchingReleaseMakespanDec, bitDecode_bitEncode, twoJobs_one_infeasible]

/-- Malformed but feasible: capacity `2` is not below the number of jobs; one batch holds both
jobs, done at `1`, and the decision problem rejects it only through `WellFormed`. -/
example : BoundedParallelBatchingReleaseMakespanFeasible (2, [(1, 0), (1, 0)], 1) ∧
    boundedParallelBatchingReleaseMakespanDec
      (bitEncode ((2, [(1, 0), (1, 0)], 1) : BoundedParallelBatchingReleaseCompletionInstance)) =
        false := by
  have hw : ¬ WellFormed
      ((2, [(1, 0), (1, 0)], 1) : BoundedParallelBatchingReleaseCompletionInstance) := by
    unfold BoundedParallelBatchingReleaseCompletion.WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, by unfold IsBatchSequence; decide, fun k => ?_, by decide,
    by decide⟩, ?_⟩
  · by_cases hk : k = 0
    · subst hk; decide
    · rw [Finset.filter_false_of_mem fun j _ => by dsimp only; omega]
      simp
  · simp [boundedParallelBatchingReleaseMakespanDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : boundedParallelBatchingReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := BoundedParallelBatchingReleaseCompletionInstance) [true] = none := rfl
  simp [boundedParallelBatchingReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespan
