/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TimetableDesignDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TimetableDesign

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TimetableDesignInstance) :
    timetableDesignDec (bitEncode i) = true ↔ WellFormed i ∧ TimetableDesignFeasible i := by
  simp [timetableDesignDec, bitDecode_bitEncode]

/-- One period, one craftsman and one task, both available in period `0`; the craftsman must
work `r` periods on the task. -/
private abbrev single (r : ℕ) : TimetableDesignInstance := (1, 1, 1, [[0]], [[0]], [[r]])

/-- The craftsman works on the task in period `0`. -/
private theorem single_one_feasible : TimetableDesignFeasible (single 1) :=
  ⟨fun _ _ _ => true, by decide, by decide, by decide, by decide⟩

/-- Two required periods cannot fit in a single period. -/
private theorem single_two_infeasible : ¬ TimetableDesignFeasible (single 2) := by
  rintro ⟨f, -, -, -, hR⟩
  have h := hR ⟨0, by decide⟩ ⟨0, by decide⟩
  have hle := Finset.card_le_univ
    (Finset.univ.filter fun h => f ⟨0, by decide⟩ ⟨0, by decide⟩ h = true)
  change _ ≤ Fintype.card (Fin 1) at hle
  change _ = 2 at h
  rw [Fintype.card_fin] at hle
  omega

/-- The decision problem accepts the encoding of `single 1`. -/
example : timetableDesignDec (bitEncode (single 1)) = true := by
  have hw : WellFormed (single 1) := by unfold WellFormed; decide
  simp [timetableDesignDec, bitDecode_bitEncode, hw, single_one_feasible]

/-- It rejects the encoding of the well-formed instance `single 2`. -/
example : WellFormed (single 2) ∧ timetableDesignDec (bitEncode (single 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [timetableDesignDec, bitDecode_bitEncode, single_two_infeasible]

/-- Condition (1): work needs a period in which both the craftsman and the task are available.
Here the craftsman is available only in period `0` and the task only in period `1`. -/
example : WellFormed ((2, 1, 1, [[0]], [[1]], [[1]]) : TimetableDesignInstance) ∧
    ¬ TimetableDesignFeasible (2, 1, 1, [[0]], [[1]], [[1]]) := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  rintro ⟨f, havail, -, -, hR⟩
  have h := hR ⟨0, by decide⟩ ⟨0, by decide⟩
  rw [Finset.filter_false_of_mem fun p _ hp => by
    have := havail _ _ p hp
    simp only [List.getD_cons_zero, List.mem_singleton] at this
    omega] at h
  exact absurd h (by decide)

/-- Condition (2): a craftsman works on at most one task per period, so one craftsman cannot
do two one-period tasks in a single period. -/
example : ¬ TimetableDesignFeasible (1, 1, 2, [[0]], [[0], [0]], [[1, 1]]) := by
  rintro ⟨f, -, hone, -, hR⟩
  have hon : ∀ t, f ⟨0, by decide⟩ t ⟨0, by decide⟩ = true := fun t => by
    have h := hR ⟨0, by decide⟩ t
    have ht : ([[1, 1]].getD 0 []).getD t 0 = 1 := by fin_cases t <;> rfl
    change _ = ([[1, 1]].getD 0 []).getD t 0 at h
    rw [ht, Finset.card_eq_one] at h
    obtain ⟨p, hp⟩ := h
    have hp0 : p = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
    have := Finset.mem_singleton_self p
    rw [← hp, Finset.mem_filter, hp0] at this
    exact this.2
  exact absurd (hone _ _ ⟨0, by decide⟩ ⟨1, by decide⟩ (hon _) (hon _)) (by decide)

/-- Malformed: an available hour outside `H`. The craftsman can still work in period `0`, so
the feasibility predicate alone accepts the instance; `WellFormed` is what rejects it. -/
example : TimetableDesignFeasible (1, 1, 1, [[0, 5]], [[0]], [[1]]) ∧
    ¬ WellFormed ((1, 1, 1, [[0, 5]], [[0]], [[1]]) : TimetableDesignInstance) ∧
    timetableDesignDec
      (bitEncode ((1, 1, 1, [[0, 5]], [[0]], [[1]]) : TimetableDesignInstance)) = false := by
  have hw : ¬ WellFormed ((1, 1, 1, [[0, 5]], [[0]], [[1]]) : TimetableDesignInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ _ _ => true, by decide, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [timetableDesignDec, bitDecode_bitEncode, hw]

/-- Malformed: a missing craftsman availability list, and a requirement row of the wrong
length. -/
example : ¬ WellFormed ((1, 1, 1, [], [[0]], [[1]]) : TimetableDesignInstance) ∧
    ¬ WellFormed ((1, 1, 1, [[0]], [[0]], [[1, 0]]) : TimetableDesignInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : timetableDesignDec [true] = false := by
  have h : bitDecode (α := TimetableDesignInstance) [true] = none := rfl
  simp [timetableDesignDec, h]

end MetaMathlibExt.Complexity.NPComplete.TimetableDesign
