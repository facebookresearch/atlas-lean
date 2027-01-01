/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditarySatDecPolyManyOneRedPathwidthBipartiteDistanceHereditary
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Logics.Propositional.CNF.Semantics

/-!
# Tests for the SAT reduction to pathwidth on bipartite distance-hereditary graphs
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace
  PathwidthBipartiteDistanceHereditarySatDecPolyManyOneRedPathwidthBipartiteDistanceHereditary

open Cslib.CookLevin Cslib.Logic.LegacyPL
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditary

/-- A single reduction handles a satisfiable formula, a contradiction, and an incomplete encoding.
-/
example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      pathwidthBipartiteDistanceHereditaryDec (f (encodeCNF [[(0, false)]])) = true ∧
      pathwidthBipartiteDistanceHereditaryDec (f (encodeCNF [[(0, false)], [(0, true)]])) = false ∧
      pathwidthBipartiteDistanceHereditaryDec (f [true]) = false := by
  obtain ⟨f, hf, agrees⟩ := satDec_polyManyOneRed_pathwidthBipartiteDistanceHereditary
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← agrees, satDec_encodeCNF, cnfSat_iff_exists_satisfies]
    exact ⟨fun _ => false, by simp [CNF.Satisfies, CNFClause.Satisfies, CNFLiteral.Satisfies]⟩
  · rw [← agrees]
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨assign, hs⟩ := cnfSat_iff_exists_satisfies.mp ((satDec_encodeCNF _).mp yes)
    cases h : assign 0
    · simpa [h, CNFClause.Satisfies, CNFLiteral.Satisfies] using hs [(0, true)] (by simp)
    · simpa [h, CNFClause.Satisfies, CNFLiteral.Satisfies] using hs [(0, false)] (by simp)
  · rw [← agrees]
    exact satDec_of_decodeCNF_eq_none (by decide)

end PathwidthBipartiteDistanceHereditarySatDecPolyManyOneRedPathwidthBipartiteDistanceHereditary
end CSLibExtTest.Complexity.NPComplete
