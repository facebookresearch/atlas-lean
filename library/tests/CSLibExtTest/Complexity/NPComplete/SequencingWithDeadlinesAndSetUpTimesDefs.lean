/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimesDefs
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardinessDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SequencingWithDeadlinesAndSetUpTimesInstance) :
    sequencingWithDeadlinesAndSetUpTimesDec (bitEncode i) = true ↔
      WellFormed i ∧ SequencingWithDeadlinesAndSetUpTimesFeasible i := by
  simp [sequencingWithDeadlinesAndSetUpTimesDec, bitDecode_bitEncode]

/-- Two compilers of set-up time `1`; task `0` of compiler `0` due at `1`, task `1` of compiler
`1` due at `d`. -/
private abbrev two (d : ℕ) : SequencingWithDeadlinesAndSetUpTimesInstance :=
  ([1, 1], [(1, 1, 0), (1, d, 1)])

/-- Task `0` in `[0, 1)`, the set-up in `[1, 2)`, task `1` in `[2, 3)`. -/
private theorem two_three_feasible : SequencingWithDeadlinesAndSetUpTimesFeasible (two 3) :=
  ⟨![0, 2], by unfold IsOneProcessorSchedule taskLength; decide,
    by unfold taskLength deadline; decide,
    by unfold taskLength compiler setUpTime; decide⟩

/-- Task `0` must run in `[0, 1)`, so task `1`, due at `2`, has no room for the set-up. -/
private theorem two_two_infeasible : ¬ SequencingWithDeadlinesAndSetUpTimesFeasible (two 2) := by
  rintro ⟨σ, ⟨hi, -⟩, hd, hs⟩
  have h0 : σ 0 + 1 ≤ 1 := hd 0
  have h1 : σ 1 + 1 ≤ 2 := hd 1
  have hne : σ 0 ≠ σ 1 := fun h => absurd (hi h) (by decide)
  have h := hs 0 1 (by omega) (fun t'' h => by omega) (by unfold compiler; decide)
  change σ 0 + 1 + 1 ≤ σ 1 at h
  omega

/-- The decision problem accepts the encoding of `two 3`. -/
example : sequencingWithDeadlinesAndSetUpTimesDec (bitEncode (two 3)) = true := by
  have hw : WellFormed (two 3) := by unfold WellFormed; decide
  simp [sequencingWithDeadlinesAndSetUpTimesDec, bitDecode_bitEncode, hw, two_three_feasible]

/-- It rejects the encoding of the well-formed instance `two 2`. -/
example : WellFormed (two 2) ∧
    sequencingWithDeadlinesAndSetUpTimesDec (bitEncode (two 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [sequencingWithDeadlinesAndSetUpTimesDec, bitDecode_bitEncode, two_two_infeasible]

/-- Two tasks of the same compiler need no set-up between them. -/
example : SequencingWithDeadlinesAndSetUpTimesFeasible ([1], [(1, 1, 0), (1, 2, 0)]) :=
  ⟨![0, 1], by unfold IsOneProcessorSchedule taskLength; decide,
    by unfold taskLength deadline; decide,
    by unfold taskLength compiler setUpTime; decide⟩

/-- Two compilers; task `1` names compiler `2`. -/
private abbrev bad : SequencingWithDeadlinesAndSetUpTimesInstance :=
  ([1, 1], [(1, 1, 0), (1, 2, 2)])

/-- Malformed: task `1` names compiler `2`, outside the two listed compilers. Its set-up time
reads as `0` (`getD`), so the feasibility predicate alone accepts the deadline `2`. -/
example : SequencingWithDeadlinesAndSetUpTimesFeasible bad ∧ ¬ WellFormed bad ∧
    sequencingWithDeadlinesAndSetUpTimesDec (bitEncode bad) = false := by
  have hw : ¬ WellFormed bad := by unfold WellFormed; decide
  refine ⟨⟨![0, 1], by unfold IsOneProcessorSchedule taskLength; decide,
    by unfold taskLength deadline; decide,
    by unfold taskLength compiler setUpTime; decide⟩, hw, ?_⟩
  simp [sequencingWithDeadlinesAndSetUpTimesDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of length `0`. -/
example : ¬ WellFormed (([1], [(0, 1, 0)]) : SequencingWithDeadlinesAndSetUpTimesInstance) := by
  unfold WellFormed; decide

/-- Malformed: a deadline `0`. -/
example : ¬ WellFormed (([1], [(1, 0, 0)]) : SequencingWithDeadlinesAndSetUpTimesInstance) := by
  unfold WellFormed; decide

/-- `IsOneProcessorSchedule` is the [SS1] one-processor schedule of
`SequencingToMinimizeWeightedTardiness`, word for word. -/
example {n : ℕ} (l σ : Fin n → ℕ) :
    IsOneProcessorSchedule l σ ↔ SequencingToMinimizeWeightedTardiness.IsOneProcessorSchedule l σ :=
  Iff.rfl

/-- Two tasks may not start at the same time. -/
example : ¬ IsOneProcessorSchedule ![1, 1] ![0, 0] := by unfold IsOneProcessorSchedule; decide

/-- Nor overlap. -/
example : ¬ IsOneProcessorSchedule ![2, 1] ![0, 1] := by unfold IsOneProcessorSchedule; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : sequencingWithDeadlinesAndSetUpTimesDec [true] = false := by
  have h : bitDecode (α := SequencingWithDeadlinesAndSetUpTimesInstance) [true] = none := rfl
  simp [sequencingWithDeadlinesAndSetUpTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes
