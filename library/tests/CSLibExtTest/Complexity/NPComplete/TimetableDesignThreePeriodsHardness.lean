/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TimetableDesignThreePeriodsHardness
import CSLibExt.Complexity.NPComplete.TimetableDesignThreePeriodsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to TIMETABLE DESIGN with three work periods
-/

namespace CSLibExtTest.Complexity.NPComplete.TimetableDesignThreePeriodsHardness

open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TimetableDesignThreePeriods

-- With its membership in NP, the reduction makes the problem NP-complete.
example : NPComplete timetableDesignThreePeriodsDec :=
  NPComplete.mk timetableDesignThreePeriods_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_timetableDesignThreePeriods)

-- One polynomial-time map handles formulas of either truth value and malformed inputs.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ φ, timetableDesignThreePeriodsDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    (∀ x, decodeCNF x = none → timetableDesignThreePeriodsDec (f x) = false) := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_timetableDesignThreePeriods
  refine ⟨f, hf, fun φ => ?_, fun x hx => ?_⟩
  · rw [← h, satDec_encodeCNF]
  · rw [← h, satDec_of_decodeCNF_eq_none hx]

-- One isolated vertex: twelve craftsmen, six tasks, and the craftsman of the vertex has to work on
-- the first task of each of its three chains.
example : (graphInstance 1 []).2.1 = 12 ∧ (graphInstance 1 []).2.2.1 = 6 ∧
    (graphInstance 1 []).2.2.2.2.2.head? = some [1, 1, 1, 0, 0, 0] := by decide

-- A triangle has a proper coloring with three colors.
example : timetableDesignThreePeriodsDec
    (bitEncode (graphInstance 3 [(0, 1), (1, 2), (2, 0)])) = true :=
  (graphInstance_correct (by decide)).mpr ⟨Fin.ofNat 3, by
    unfold Cslib.Complexity.Karp.ColProper; decide⟩

-- The complete graph on four vertices has none.
example : timetableDesignThreePeriodsDec
    (bitEncode (graphInstance 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false := by
  rw [Bool.eq_false_iff, ne_eq, graphInstance_correct (by decide)]
  rintro ⟨c, hc⟩
  simp only [Cslib.Complexity.Karp.ColProper, List.forall_mem_cons] at hc
  have four : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z = w := by decide
  exact hc.2.2.2.2.2.1 (four _ _ _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1)

end CSLibExtTest.Complexity.NPComplete.TimetableDesignThreePeriodsHardness
