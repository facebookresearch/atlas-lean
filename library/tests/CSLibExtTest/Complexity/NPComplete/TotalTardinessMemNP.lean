/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TotalTardinessMemNP

/-!
# TOTAL TARDINESS NP membership tests

The tests decide two instances with the same two jobs, one whose bound some ordering meets and one
whose bound no ordering meets, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.TotalTardinessMemNP

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TotalTardiness

-- Job `0` takes `2` time units and is due at `2`, job `1` takes `1` and is due at `1`. Running job
-- `1` first ends the jobs at times `1` and `3`, with tardiness `0 + 1`; the other order ends them
-- at times `2` and `3`, with tardiness `0 + 2`.
private def lateJobs : List (ℕ × ℕ) := [(2, 2), (1, 1)]

example : TotalTardinessValue lateJobs [1, 0] = 1 := by decide

example : TotalTardinessValue lateJobs [0, 1] = 2 := by decide

private theorem lateJobs_feasible : TotalTardinessFeasible (lateJobs, 1) :=
  ⟨[1, 0], by decide, by decide⟩

-- Decided as in the acceptance examples of the tests of `TotalTardinessDefs`.
private theorem lateJobs_accepted :
    totalTardinessDec (bitEncode ((lateJobs, 1) : TotalTardinessInstance)) = true := by
  simp [totalTardinessDec, bitDecode_bitEncode, lateJobs_feasible]

private theorem lateJobs_rejected :
    totalTardinessDec (bitEncode ((lateJobs, 0) : TotalTardinessInstance)) = false := by
  simp only [totalTardinessDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨order, hp, hv⟩
  have hl : order.length = 2 := by simpa [lateJobs] using hp.length_eq
  match order, hl, hp, hv with
  | [a, b], _, hp, hv =>
    have ha : a < 2 := List.mem_range.mp (hp.subset (by simp))
    have hb : b < 2 := List.mem_range.mp (hp.subset (by simp))
    have hab : a ≠ b := by
      have := hp.nodup_iff.mpr List.nodup_range
      simpa using this
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    all_goals first | exact absurd rfl hab | revert hv; decide

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode ((lateJobs, 1) : TotalTardinessInstance)).length ∧
        R (bitEncode ((lateJobs, 1) : TotalTardinessInstance), w) = true := by
  obtain ⟨p, R, hR, hiff⟩ := totalTardiness_mem_NP
  exact ⟨p, R, hR, (hiff _).mp lateJobs_accepted⟩

end CSLibExtTest.Complexity.NPComplete.TotalTardinessMemNP
