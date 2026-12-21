/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (UnitJobs Prec)
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness
  (IsUnitOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One machine, two unit jobs released at `0` and due at `1`, and the bound `K` on late
jobs. -/
private abbrev twoJobs (K : ℕ) : UnitOpenShopReleaseLateJobsInstance :=
  (1, [([1], 0, 1), ([1], 0, 1)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : UnitOpenShopReleaseLateJobsInstance) :
    unitOpenShopReleaseLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitOpenShopReleaseLateJobsFeasible i := by
  simp [unitOpenShopReleaseLateJobsDec, bitDecode_bitEncode]

/-- The accessors read the release date and the due date of a job. -/
example : releaseDate (1, [([1], 3, 4)], 0) ⟨0, by decide⟩ = 3 ∧
    dueDate (1, [([1], 3, 4)], 0) ⟨0, by decide⟩ = 4 := ⟨rfl, rfl⟩

/-- The two jobs are well formed for any bound. -/
private theorem twoJobs_wellFormed (K : ℕ) : WellFormed (twoJobs K) :=
  ⟨by dsimp only; decide, by unfold UnitJobs; dsimp only; decide⟩

/-- Job `j` at time `j`: only job `1` is late. -/
private theorem twoJobs_one_feasible : UnitOpenShopReleaseLateJobsFeasible (twoJobs 1) :=
  ⟨fun _ j => j.1, ⟨by decide, by decide, by unfold Prec; decide⟩, by decide, by decide⟩

/-- The machine starts the two jobs at different times, so one completes at `2` or later and
is late. -/
private theorem twoJobs_zero_infeasible :
    ¬ UnitOpenShopReleaseLateJobsFeasible (twoJobs 0) := by
  rintro ⟨σ, ⟨hmach, -, -⟩, -, hK⟩
  have hne : σ 0 0 ≠ σ 0 1 := fun h => absurd (hmach 0 h) (by decide)
  obtain ⟨j, hj⟩ : ∃ j, 1 ≤ σ 0 j := by
    rcases Nat.eq_zero_or_pos (σ 0 0) with h | h
    · exact ⟨1, by omega⟩
    · exact ⟨0, h⟩
  have hpos : 0 < (Finset.univ.filter fun j => ∃ k, dueDate (twoJobs 0) j < σ k j + 1).card :=
    Finset.card_pos.mpr ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact
      ⟨0, by
        have hd : dueDate (twoJobs 0) j = 1 := by fin_cases j <;> rfl
        omega⟩⟩
  change _ ≤ 0 at hK
  omega

/-- A job cannot start before its release date: released at `1` and due at `1`, it is late. -/
example : ¬ UnitOpenShopReleaseLateJobsFeasible (1, [([1], 1, 1)], 0) := by
  rintro ⟨σ, -, hr, hK⟩
  have r := hr 0 0
  change 1 ≤ σ 0 0 at r
  have hpos : 0 < (Finset.univ.filter fun j =>
      ∃ k, dueDate (1, [([1], 1, 1)], 0) j < σ k j + 1).card :=
    Finset.card_pos.mpr ⟨0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact
      ⟨0, by change 1 < σ 0 0 + 1; omega⟩⟩
  change _ ≤ 0 at hK
  omega

/-- The decision problem accepts the encoding of `twoJobs 1`. -/
example : unitOpenShopReleaseLateJobsDec (bitEncode (twoJobs 1)) = true := by
  simp [unitOpenShopReleaseLateJobsDec, bitDecode_bitEncode, twoJobs_wellFormed,
    twoJobs_one_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 0`. -/
example : WellFormed (twoJobs 0) ∧
    unitOpenShopReleaseLateJobsDec (bitEncode (twoJobs 0)) = false :=
  ⟨twoJobs_wellFormed 0, by
    simp [unitOpenShopReleaseLateJobsDec, bitDecode_bitEncode, twoJobs_zero_infeasible]⟩

/-- Malformed but feasible: with no machines no operation runs late, so the bound `0` holds; the
decision problem rejects the instance only through `WellFormed`. -/
example : UnitOpenShopReleaseLateJobsFeasible (0, [([], 0, 0)], 0) ∧
    unitOpenShopReleaseLateJobsDec
      (bitEncode ((0, [([], 0, 0)], 0) : UnitOpenShopReleaseLateJobsInstance)) = false := by
  have hw : ¬ WellFormed ((0, [([], 0, 0)], 0) : UnitOpenShopReleaseLateJobsInstance) :=
    fun h => absurd h.1 (by decide)
  refine ⟨⟨fun _ _ => 0, ⟨by decide, by decide, by unfold Prec; decide⟩, by decide, by decide⟩,
    ?_⟩
  simp [unitOpenShopReleaseLateJobsDec, bitDecode_bitEncode, hw]

/-- Malformed: an operation of length `2`, or a job with too few operations. -/
example : ¬ WellFormed ((1, [([2], 0, 1)], 0) : UnitOpenShopReleaseLateJobsInstance) ∧
    ¬ WellFormed ((2, [([1], 0, 1)], 0) : UnitOpenShopReleaseLateJobsInstance) := by
  constructor <;> unfold WellFormed UnitJobs <;> decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitOpenShopReleaseLateJobsDec [true] = false := by
  have h : bitDecode (α := UnitOpenShopReleaseLateJobsInstance) [true] = none := rfl
  simp [unitOpenShopReleaseLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs
