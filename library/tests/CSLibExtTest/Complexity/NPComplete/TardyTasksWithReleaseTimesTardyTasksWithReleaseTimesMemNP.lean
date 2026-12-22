/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TardyTasksWithReleaseTimesTardyTasksWithReleaseTimesMemNP

/-!
# Tests for `tardyTasksWithReleaseTimes_mem_NP`

The same verifier must accept a tight schedule and reject two unavoidable misses,
an excessive bound, and a truncated input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes

open BitstringEncoding ComplexityTheory
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

private abbrev tight : TardyTasksWithReleaseTimesInstance := ([(2, 1, 3), (2, 2, 4)], 1)
private abbrev misses : TardyTasksWithReleaseTimesInstance := ([(2, 1, 2), (1, 3, 3)], 1)
private abbrev invalid : TardyTasksWithReleaseTimesInstance := (tight.1, 3)

private theorem tight_yes : tardyTasksWithReleaseTimesDec (bitEncode tight) = true := by
  have hw : WellFormed tight := by unfold WellFormed; decide
  have hf : TardyTasksWithReleaseTimesFeasible tight :=
    ⟨fun t => 1 + 2 * t.val, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩
  simp [tardyTasksWithReleaseTimesDec, hw, hf]

private theorem misses_no : tardyTasksWithReleaseTimesDec (bitEncode misses) = false := by
  have hf : ¬ TardyTasksWithReleaseTimesFeasible misses := by
    rintro ⟨σ, -, hr, hc⟩
    have forced : ∀ j, deadline misses j < releaseTime misses j + taskLength misses j := by
      decide
    rw [Finset.filter_true_of_mem fun j _ =>
      (forced j).trans_le (Nat.add_le_add_right (hr j) _)] at hc
    exact absurd hc (by decide)
  simp [tardyTasksWithReleaseTimesDec, hf]

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode tight).length ∧ V (bitEncode tight, w)) ∧
    ∀ x ∈ [bitEncode misses, bitEncode invalid, [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, hV, h⟩ := tardyTasksWithReleaseTimes_mem_NP
  refine ⟨p, V, hV, (h _).mp tight_yes, ?_⟩
  intro x hx w hw
  apply Bool.eq_false_iff.mpr
  intro hv
  have hy := (h x).mpr ⟨w, hw, hv⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · simp [misses_no] at hy
  · have hwf : ¬ WellFormed invalid := by unfold WellFormed; decide
    simp [tardyTasksWithReleaseTimesDec, hwf] at hy
  · have hd : bitDecode (α := TardyTasksWithReleaseTimesInstance) [true] = none := rfl
    simp [tardyTasksWithReleaseTimesDec, hd] at hy

end MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes
