/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TimetableDesignThreePeriodsMemNP

/-!
# Tests for three-period TIMETABLE DESIGN in NP

Two craftsmen need the same task. Distinct available hours allow a schedule, whereas a shared
single hour forces a collision. The same verifier must reject a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.TimetableDesignThreePeriodsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete TimetableDesign TimetableDesignThreePeriods

private abbrev sharedTask (h : ℕ) : TimetableDesignInstance :=
  (3, 2, 1, [[0], [h]], [[0, 1, 2]], [[1], [1]])

private theorem distinct_hours :
    timetableDesignThreePeriodsDec (bitEncode (sharedTask 1)) = true := by
  simp only [timetableDesignThreePeriodsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold RestrictedWellFormed WellFormed; decide, fun c _ h => decide (c.val = h.val),
    by decide, by decide, by decide, by decide⟩

private theorem collision : timetableDesignThreePeriodsDec (bitEncode (sharedTask 0)) = false := by
  simp only [timetableDesignThreePeriodsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, f, ha, _, hu, hr⟩
  have work (c : Fin 2) : f c 0 0 = true := by
    have eq : (([[1], [1]] : List (List ℕ)).getD c []).getD 0 0 = 1 ∧
        ([[0], [0]] : List (List ℕ)).getD c [] = [0] := by revert c; decide
    have hcard := hr c 0
    change _ = (([[1], [1]] : List (List ℕ)).getD c []).getD 0 0 at hcard
    rw [eq.1, Finset.card_eq_one_iff_existsUnique] at hcard
    obtain ⟨k, hk, _⟩ := hcard
    have he := (Finset.mem_filter.mp hk).2
    have hav : k.val ∈ ([[0], [0]] : List (List ℕ)).getD c [] := (ha c 0 k he).1
    rw [eq.2, List.mem_singleton] at hav
    rwa [show k = 0 from Fin.ext hav] at he
  exact absurd (hu 0 0 0 1 (work 0) (work 1)) (by decide)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (sharedTask 1)).length ∧
      V (bitEncode (sharedTask 1), w) = true) ∧
    ∀ x ∈ [bitEncode (sharedTask 0), [true]], ∀ w : List Bool,
      w.length ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, hp, spec⟩ := timetableDesignThreePeriods_mem_NP
  refine ⟨p, V, hp, (spec _).mp distinct_hours, ?_⟩
  intro x hx w hw
  have hn : timetableDesignThreePeriodsDec x = false := by
    rw [List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact collision
    · rfl
  exact Bool.eq_false_iff.mpr fun he => Bool.false_ne_true (hn.symm.trans
    ((spec x).mpr ⟨w, hw, he⟩))

-- With no tasks the single requirement row and all availability lists may be empty.
example : timetableDesignThreePeriodsDec
    (bitEncode ((3, 1, 0, [[]], [], [[]]) : TimetableDesignInstance)) = true := by
  simp only [timetableDesignThreePeriodsDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold RestrictedWellFormed WellFormed; decide, fun _ _ _ => false,
    by decide, by decide, by decide, by decide⟩

end CSLibExtTest.Complexity.NPComplete.TimetableDesignThreePeriodsMemNP
