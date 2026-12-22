/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TotalCompletionTimeWithReleaseTimesInstance) :
    totalCompletionTimeWithReleaseTimesDec (bitEncode i) = true ↔
      WellFormed i ∧ TotalCompletionTimeWithReleaseTimesFeasible i := by
  simp [totalCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := TotalCompletionTimeWithReleaseTimesInstance

/-- Tasks `(1, 0)` and `(1, 1)` (length, release time), bound `3`. -/
private abbrev yes : Inst := ([(1, 0), (1, 1)], 3)

/-- The same tasks with bound `2`. -/
private abbrev no : Inst := ([(1, 0), (1, 1)], 2)

/-- Starting each task at its release time: completion times `1` and `2`. -/
private theorem yes_feasible : TotalCompletionTimeWithReleaseTimesFeasible yes :=
  ⟨fun t => t, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : totalCompletionTimeWithReleaseTimesDec (bitEncode yes) = true := by
  have hw : WellFormed yes := by unfold WellFormed; decide
  simp [totalCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, hw, yes_feasible]

/-- Task `1` is released at `1`, so it completes at `2` or later and task `0` at `1` or later:
the total is at least `3`. -/
private theorem no_infeasible : ¬ TotalCompletionTimeWithReleaseTimesFeasible no := by
  rintro ⟨σ, -, hrel, hsum⟩
  have h1 := hrel 1
  have e : taskLength no 0 = 1 ∧ taskLength no 1 = 1 ∧ releaseTime no 1 = 1 := by decide
  change ∑ t : Fin 2, (σ t + taskLength no t) ≤ 2 at hsum
  simp only [Fin.sum_univ_two] at hsum
  rw [e.1, e.2.1] at hsum
  rw [e.2.2] at h1
  omega

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ totalCompletionTimeWithReleaseTimesDec (bitEncode no) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [totalCompletionTimeWithReleaseTimesDec, bitDecode_bitEncode, no_infeasible]

/-- Release times bind: one task `(1, 5)` completes at `6` at the earliest, so the bound `5` is
infeasible. -/
example : ¬ TotalCompletionTimeWithReleaseTimesFeasible (([(1, 5)], 5) : Inst) := by
  rintro ⟨σ, -, hrel, hsum⟩
  have h := hrel 0
  change ∑ t : Fin 1, (σ t + taskLength (([(1, 5)], 5) : Inst) t) ≤ 5 at hsum
  simp only [Fin.sum_univ_one] at hsum
  have e : taskLength (([(1, 5)], 5) : Inst) 0 = 1 ∧ releaseTime (([(1, 5)], 5) : Inst) 0 = 5 :=
    by decide
  omega

/-- A task of length `0` released at `0` adds `0`, so the instance is feasible, but it is
malformed; so is the empty instance with bound `0`. -/
example : TotalCompletionTimeWithReleaseTimesFeasible (([(0, 0)], 1) : Inst) ∧
    ¬ WellFormed (([(0, 0)], 1) : Inst) ∧
    TotalCompletionTimeWithReleaseTimesFeasible (([], 0) : Inst) ∧
    ¬ WellFormed (([], 0) : Inst) := by
  refine ⟨⟨fun _ => 0, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩, ?_,
    ⟨fun t => t.elim0, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩, ?_⟩ <;>
    (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : totalCompletionTimeWithReleaseTimesDec [true] = false := by
  have h : bitDecode (α := TotalCompletionTimeWithReleaseTimesInstance) [true] = none := rfl
  simp [totalCompletionTimeWithReleaseTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes
