/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CollapseToOneComplexHardness
import CSLibExt.Complexity.NPComplete.CollapseToOneComplexMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX

The public statement, and the complexes built from three small formulas.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CollapseToOneComplex

-- Membership in NP and the reduction have the same decision problem.
example : Cslib.Complexity.NPComplete collapseToOneComplexDec :=
  .mk collapseToOneComplex_mem_NP (.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_collapseToOneComplex)

-- One clause that repeats a literal.
example : CollapseToOneComplexFeasible (reduce (1, [[(0, true), (0, true), (0, true)]])) :=
  ((reduce_correct _).mpr ⟨(wellFormedB_iff _).mp rfl, [true], rfl, by
    simp [Cslib.Logic.LegacyPL.CNF.Satisfies, Cslib.Logic.LegacyPL.CNFClause.Satisfies,
      Cslib.Logic.LegacyPL.CNFLiteral.Satisfies]⟩).2

-- A second clause with the opposite literal locks the complex.
example : ¬ CollapseToOneComplexFeasible
    (reduce (1, [[(0, true), (0, true), (0, true)], [(0, false), (0, false), (0, false)]])) := by
  intro h
  have hw : WellFormed (reduce (1, [[(0, true), (0, true), (0, true)],
      [(0, false), (0, false), (0, false)]])) := wellFormed_output (Nat.succ_pos _)
  obtain ⟨-, a, -, ha⟩ := (reduce_correct _).mp ⟨hw, h⟩
  simp [Cslib.Logic.LegacyPL.CNF.Satisfies, Cslib.Logic.LegacyPL.CNFClause.Satisfies,
    Cslib.Logic.LegacyPL.CNFLiteral.Satisfies] at ha

-- A clause with one literal is malformed, although the formula is satisfiable.
example : ¬ WellFormed (reduce (1, [[(0, true)]])) := by
  simp [reduce, wellFormedB, WellFormed]

end MetaMathlibExt.Complexity.NPComplete.CollapseToOneComplex
