/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDateWeightedEarlinessTardinessCommonDueDateMemNP
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate

open BitstringEncoding

/-- Two jobs `(p, w) = (2, 1)` and `(1, 3)`, due date `3`, bound `k`. -/
private abbrev instanceAt (k : ℕ) : WeightedEarlinessTardinessCommonDueDateInstance :=
  ([(2, 1), (1, 3)], 3, k)

/-- Starting the jobs at `0` and `2` costs `1 * |2 - 3| + 3 * |3 - 3| = 1`. -/
private theorem accepts_at_one :
    weightedEarlinessTardinessCommonDueDateDec (bitEncode (instanceAt 1)) = true := by
  have hw : WellFormed (instanceAt 1) := by unfold WellFormed; decide
  have hf : WeightedEarlinessTardinessCommonDueDateFeasible (instanceAt 1) :=
    ⟨fun t => 2 * t.val, by decide, by decide⟩
  simp [weightedEarlinessTardinessCommonDueDateDec, hw, hf]

/-- A cost of `0` would force both jobs to complete at the due date, so they would overlap. -/
private theorem rejects_at_zero :
    weightedEarlinessTardinessCommonDueDateDec (bitEncode (instanceAt 0)) = false := by
  have hf : ¬ WeightedEarlinessTardinessCommonDueDateFeasible (instanceAt 0) := by
    rintro ⟨S, hs, hc⟩
    have hc' : ∑ t : Fin 2, ((instanceAt 0).1.get t).2 *
        (((S t + ((instanceAt 0).1.get t).1 : ℕ) : ℤ) - (instanceAt 0).2.1).natAbs ≤ 0 := hc
    rw [Fin.sum_univ_two] at hc'
    change 1 * (((S 0 + 2 : ℕ) : ℤ) - 3).natAbs + 3 * (((S 1 + 1 : ℕ) : ℤ) - 3).natAbs ≤ 0
      at hc'
    have h01 := hs 0 1 (by decide)
    change S 0 + 2 ≤ S 1 ∨ S 1 + 1 ≤ S 0 at h01
    omega
  simp [weightedEarlinessTardinessCommonDueDateDec, hf]

/-- A due date below the total processing time `3` makes the instance malformed. -/
private theorem rejects_restrictive_due_date :
    weightedEarlinessTardinessCommonDueDateDec
      (bitEncode (([(2, 1), (1, 3)], 2, 100) : WeightedEarlinessTardinessCommonDueDateInstance)) =
      false := by
  have hw : ¬ WellFormed (([(2, 1), (1, 3)], 2, 100) :
      WeightedEarlinessTardinessCommonDueDateInstance) := by unfold WellFormed; decide
  simp [weightedEarlinessTardinessCommonDueDateDec, hw]

/-- A job with processing time `0` makes the instance malformed. -/
private theorem rejects_zero_processing_time :
    weightedEarlinessTardinessCommonDueDateDec
      (bitEncode (([(0, 1), (1, 3)], 3, 100) : WeightedEarlinessTardinessCommonDueDateInstance)) =
      false := by
  have hw : ¬ WellFormed (([(0, 1), (1, 3)], 3, 100) :
      WeightedEarlinessTardinessCommonDueDateInstance) := by unfold WellFormed; decide
  simp [weightedEarlinessTardinessCommonDueDateDec, hw]

/-- A job of weight `0` costs nothing wherever it runs, so the bound `0` is met. -/
private theorem accepts_zero_weight_job :
    weightedEarlinessTardinessCommonDueDateDec
      (bitEncode (([(2, 0), (1, 3)], 3, 0) : WeightedEarlinessTardinessCommonDueDateInstance)) =
      true := by
  have hw : WellFormed (([(2, 0), (1, 3)], 3, 0) :
      WeightedEarlinessTardinessCommonDueDateInstance) := by unfold WellFormed; decide
  have hf : WeightedEarlinessTardinessCommonDueDateFeasible
      (([(2, 0), (1, 3)], 3, 0) : WeightedEarlinessTardinessCommonDueDateInstance) :=
    ⟨fun t => 2 * t.val, by decide, by decide⟩
  simp [weightedEarlinessTardinessCommonDueDateDec, hw, hf]

/-- The membership theorem itself. -/
example : weightedEarlinessTardinessCommonDueDateDec ∈ Cslib.Complexity.NP :=
  weightedEarlinessTardinessCommonDueDate_mem_NP

end MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate
