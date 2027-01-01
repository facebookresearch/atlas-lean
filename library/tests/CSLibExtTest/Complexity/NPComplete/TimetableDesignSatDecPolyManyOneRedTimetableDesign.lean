/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TimetableDesignSatDecPolyManyOneRedTimetableDesign
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to TIMETABLE DESIGN

One polynomial-time map must preserve satisfiability of a formula that forces two variables,
reject a contradictory formula with nonempty clauses, and reject an invalid encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.TimetableDesignSatDecPolyManyOneRedTimetableDesign

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TimetableDesign

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      timetableDesignDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
      timetableDesignDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      timetableDesignDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_timetableDesign
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun i => i == 0, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨σ, hσ⟩
    have ht : σ 0 = true := by simpa using hσ [(0, true)] (by simp)
    have hf' : σ 0 = false := by simpa using hσ [(0, false)] (by simp)
    exact (show true ≠ false by decide) (ht.symm.trans hf')
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.TimetableDesignSatDecPolyManyOneRedTimetableDesign
