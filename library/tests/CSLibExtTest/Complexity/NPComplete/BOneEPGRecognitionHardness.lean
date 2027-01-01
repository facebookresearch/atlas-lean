/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BOneEPGRecognitionHardness
import CSLibExt.Complexity.NPComplete.BOneEPGRecognitionBOneEPGRecognitionMemNP
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatCorrect

/-! # Tests for the reduction from SAT to B₁-EPG GRAPH RECOGNITION -/

namespace CSLibExtTest.Complexity.NPComplete.BOneEPGRecognitionHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.BOneEPGRecognition

-- Together with membership in NP, the reduction gives NP-completeness of the same problem.
example : NPComplete bOneEPGRecognitionDec :=
  ⟨bOneEPGRecognition_mem_NP, .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_bOneEPGRecognition⟩

-- The code of a formula maps to a yes-instance exactly if the formula is satisfiable, and the
-- empty bit string, which encodes no formula, maps to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧ bOneEPGRecognitionDec (f []) = false ∧
    ∀ φ, bOneEPGRecognitionDec (f (encodeCNF φ)) = true ↔ CNFSat φ := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_bOneEPGRecognition
  have value (x : List Bool) : bOneEPGRecognitionDec (f x) = true ↔ IsSATEncoded x := by
    rw [← h, satDec]
    split <;> simp_all [SATLang]
  refine ⟨f, hf, ?_, fun φ => (value _).trans ⟨?_, fun hs => ⟨φ, rfl, hs⟩⟩⟩
  · rw [Bool.eq_false_iff, Ne, value]
    exact fun ⟨φ, he, _⟩ => Karp.encodeCNF_ne_nil φ he
  · exact fun ⟨_, he, hs⟩ => encodeCNF_injective he ▸ hs

-- One clause gives a representable graph.
example : BOneEPGRecognitionFeasible (graph 3 [[0, 1, 2]]) :=
  (feasible_iff_mixed (by unfold Valid; decide)).mpr ⟨fun X => decide (X = 0), by
    unfold Mixed entry
    decide⟩

-- Every two-valued assignment is constant on a line of the Fano plane.
example : ¬BOneEPGRecognitionFeasible (graph 7
    [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]]) := by
  rw [feasible_iff_mixed (by unfold Valid; decide)]
  rintro ⟨b, hb⟩
  have fano : ∀ p q r s t u v : Bool, ¬(¬(p = q ∧ p = r) ∧ ¬(p = s ∧ p = t) ∧ ¬(p = u ∧ p = v) ∧
      ¬(q = s ∧ q = u) ∧ ¬(q = t ∧ q = v) ∧ ¬(r = s ∧ r = v) ∧ ¬(r = t ∧ r = u)) := by
    decide
  exact fano (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) ⟨hb 0 (by decide), hb 1 (by decide),
    hb 2 (by decide), hb 3 (by decide), hb 4 (by decide), hb 5 (by decide), hb 6 (by decide)⟩

-- Collinear arms touch if they overlap in positive length, not if they only meet in a point.
example : Touch ⟨0, 0, 2, 0⟩ ⟨1, 0, 3, 1⟩ := by simp [Touch, Overlap]

example : ¬Touch ⟨0, 0, 1, 0⟩ ⟨1, 0, 3, 1⟩ := by simp [Touch, Overlap]

-- Two paths that cross at a grid point have no grid edge in common.
example : ¬Touch ⟨1, 0, 1, 2⟩ ⟨0, 1, 2, 1⟩ := by simp [Touch, Overlap]

end CSLibExtTest.Complexity.NPComplete.BOneEPGRecognitionHardness
