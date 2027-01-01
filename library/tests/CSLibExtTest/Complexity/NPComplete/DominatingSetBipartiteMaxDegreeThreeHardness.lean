/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThreeHardness
import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to DOMINATING SET on bipartite graphs of maximum degree 3 -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree

open DominatingSet Cslib.CookLevin Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

-- With membership in NP, the reduction gives NP-completeness.
example : Cslib.Complexity.NPComplete dominatingSetBipartiteMaxDegreeThreeDec :=
  Cslib.Complexity.NPComplete.mk dominatingSetBipartiteMaxDegreeThree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_dominatingSetBipartiteMaxDegreeThree)

-- One vertex and no edge: three cycles of length six, all joined to the vertex `18`.
example : build 1 [] = (19, [(0, 1), (2, 1), (2, 3), (4, 3), (4, 5), (0, 5), (6, 7), (8, 7), (8, 9),
    (10, 9), (10, 11), (6, 11), (12, 13), (14, 13), (14, 15), (16, 15), (16, 17), (12, 17),
    (0, 18), (6, 18), (12, 18)], 6) := by decide

-- An edge gives a yes-instance, on six cycles of length twelve.
example : (build 2 [(0, 1)]).1 = 77 ∧ (build 2 [(0, 1)]).2.1.length = 84 ∧
    (build 2 [(0, 1)]).2.2 = 24 := by decide

example : WellFormed (build 2 [(0, 1)]) ∧ DominatingSetFeasible (build 2 [(0, 1)]) :=
  (build_iff (by decide) (by decide)).mpr ⟨fun v => if v = 0 then 0 else 1, by simp [ColProper]⟩

-- The complete graph on four vertices gives a well-formed no-instance.
example : ¬ DominatingSetFeasible (build 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  have hb : ∀ e ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
      e.1 < 4 ∧ e.2 < 4 ∧ e.1 ≠ e.2 := by decide
  exact fun h => not_colorable_noCol ((colorable_iff_exists_colProper hb).mpr
    ((build_iff hb (by decide)).mp ⟨wellFormed_build hb (by decide), h⟩))

-- One map answers correctly on the empty formula, an empty clause, a clause with four literals,
-- contradictory unit clauses and two bit strings that encode no formula.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    dominatingSetBipartiteMaxDegreeThreeDec (f (encodeCNF [])) = true ∧
    dominatingSetBipartiteMaxDegreeThreeDec (f (encodeCNF [[]])) = false ∧
    dominatingSetBipartiteMaxDegreeThreeDec
      (f (encodeCNF [[(0, true), (1, true), (2, true), (3, false)]])) = true ∧
    dominatingSetBipartiteMaxDegreeThreeDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    dominatingSetBipartiteMaxDegreeThreeDec (f []) = false ∧
    dominatingSetBipartiteMaxDegreeThreeDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_dominatingSetBipartiteMaxDegreeThree
  refine ⟨f, hf, ?_⟩
  simp only [← h]
  refine ⟨?_, ?_, ?_, ?_, satDec_of_decodeCNF_eq_none rfl, satDec_of_decodeCNF_eq_none rfl⟩
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartiteMaxDegreeThree
