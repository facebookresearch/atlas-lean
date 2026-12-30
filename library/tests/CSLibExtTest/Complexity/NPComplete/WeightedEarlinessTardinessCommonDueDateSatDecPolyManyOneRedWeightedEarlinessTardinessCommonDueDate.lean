/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDateSatDecPolyManyOneRedWeightedEarlinessTardinessCommonDueDate
import CSLibExt.Computability.Complexity.DenseToBinary

/-! The reduction accepts a satisfiable formula and rejects contradictory unit clauses. -/

namespace CSLibExtTest.Complexity.NPComplete

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)
open MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
    weightedEarlinessTardinessCommonDueDateDec (f (encodeCNF [[(1, true)], [(2, false)]])) =
      true ∧
    weightedEarlinessTardinessCommonDueDateDec (f (encodeCNF [[(1, true)], [(1, false)]])) =
      false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_weightedEarlinessTardinessCommonDueDate
  refine ⟨f, hf, ?_, ?_⟩ <;> rw [← h]
  · apply (satDec_encodeCNF _).mpr
    exact ⟨fun i => decide (i = 1), by simp⟩
  · rw [Bool.eq_false_iff]
    intro hs
    obtain ⟨eval, he⟩ := (satDec_encodeCNF _).mp hs
    have pos : eval 1 = true := by simpa using he [(1, true)] (by simp)
    have neg : eval 1 = false := by simpa using he [(1, false)] (by simp)
    simp [pos] at neg

end CSLibExtTest.Complexity.NPComplete
