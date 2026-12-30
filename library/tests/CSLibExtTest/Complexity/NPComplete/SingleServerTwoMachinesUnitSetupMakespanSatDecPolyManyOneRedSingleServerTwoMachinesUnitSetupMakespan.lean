/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespanSatDecPolyManyOneRedSingleServerTwoMachinesUnitSetupMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to two-machine makespan with a single setup server -/

namespace CSLibExtTest.Complexity.NPComplete
namespace SingleServerTwoMachinesUnitSetupMakespanSatDecPolyManyOneRedSingleServerTwoMachinesUnitSetupMakespan

open MetaMathlibExt
open Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespan
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Use the same reduction on a satisfiable formula, contradictory unit clauses, and malformed input.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    singleServerTwoMachinesUnitSetupMakespanDec (f (encodeCNF [[(2, true)], [(5, false)]])) =
      true ∧
    singleServerTwoMachinesUnitSetupMakespanDec (f (encodeCNF [[(2, true)], [(2, false)]])) =
      false ∧
    singleServerTwoMachinesUnitSetupMakespanDec (f [true]) = false := by
  obtain ⟨f, hpoly, h⟩ := satDec_polyManyOneRed_singleServerTwoMachinesUnitSetupMakespan
  refine ⟨f, hpoly, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun v => v == 2, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hpos := hv [(2, true)] (by simp)
    have hneg := hv [(2, false)] (by simp)
    simp at hpos hneg
    simp [hpos] at hneg
  · rw [← h]
    have hbad : [true] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hdecode := decodeCNF_encodeCNF φ
      rw [he] at hdecode
      change none = some φ at hdecode
      contradiction
    simp [satDec, hbad]

end SingleServerTwoMachinesUnitSetupMakespanSatDecPolyManyOneRedSingleServerTwoMachinesUnitSetupMakespan
end CSLibExtTest.Complexity.NPComplete
