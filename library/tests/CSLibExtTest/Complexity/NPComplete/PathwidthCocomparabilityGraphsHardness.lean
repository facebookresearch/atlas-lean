/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphsHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Logics.Propositional.CNF.Semantics

/-!
# Tests for the SAT reduction to pathwidth on cocomparability graphs
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PathwidthCocomparabilityGraphsHardness

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open Cslib.Logic.LegacyPL

/-- The reduction accepts two compatible unit clauses, rejects contradictory unit clauses, and
rejects a truncated input. -/
example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      pathwidthCocomparabilityGraphsDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
      pathwidthCocomparabilityGraphsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      pathwidthCocomparabilityGraphsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_pathwidthCocomparabilityGraphs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF, cnfSat_iff_exists_satisfies]
    refine ⟨fun v => decide (v = 0), ?_⟩
    simp [CNF.Satisfies, CNFClause.Satisfies, CNFLiteral.Satisfies]
  · rw [← h]
    apply Bool.eq_false_iff.mpr
    intro hsat
    obtain ⟨a, ha⟩ := cnfSat_iff_exists_satisfies.mp ((satDec_encodeCNF _).mp hsat)
    have hpos : a 0 = true := by
      simpa [CNFClause.Satisfies, CNFLiteral.Satisfies] using ha [(0, true)] (by simp)
    have hneg : a 0 = false := by
      simpa [CNFClause.Satisfies, CNFLiteral.Satisfies] using ha [(0, false)] (by simp)
    simp [hpos] at hneg
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end PathwidthCocomparabilityGraphsHardness
end CSLibExtTest.Complexity.NPComplete
