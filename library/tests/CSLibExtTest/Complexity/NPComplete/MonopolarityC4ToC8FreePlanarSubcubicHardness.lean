/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubicHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to MONOPOLARITY on (C₄, …, C₈)-free planar graphs of maximum degree 3

Every leg of a clause becomes a cell with 19 vertices, and every clause has three legs.
-/

namespace CSLibExtTest.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubicHardness

open MetaMathlibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubic
open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary Cslib.CookLevin

-- The drawings of `x₀` and of `x₀ ∧ ¬x₀`, with the clause `¬x₀` below the line.
private def one : Drawing := (1, [[(0, true)]], [(0, 0)], [1], [[0]])
private def two : Drawing := (1, [[(0, true)], [(0, false)]], [(0, 0)], [1, 1], [[0], [0]])

-- A clause with one literal repeats its leg.
example : rows one = [(0, 3, true), (0, 4, true), (0, 5, true)] := by decide

example : rows two = [(0, 3, true), (0, 4, true), (0, 5, true), (0, 0, false), (0, 1, false),
    (0, 2, false)] := by decide

-- The joints between consecutive legs depend on whether they are on the same side of the line, and
-- only consecutive legs are joined.
example : arcTest (rows two) 0 11 1 4 = true ∧ arcTest (rows two) 0 18 1 0 = true ∧
    arcTest (rows two) 5 11 0 0 = true ∧ arcTest (rows two) 5 18 0 4 = true ∧
    arcTest (rows two) 0 11 2 4 = false ∧ arcTest (rows two) 5 11 0 4 = false := by decide

-- The path of a clause does not run on to the next clause.
example : arcTest (rows two) 1 6 2 6 = true ∧ arcTest (rows two) 2 6 3 6 = false := by decide

-- The formula `x₀` gives a monopolar graph on 57 vertices.
example : (reduce one).1 = 57 ∧ WellFormed (reduce one) ∧ MonopolarityFeasible (reduce one) := by
  have h := (okay_iff one).mp (by decide)
  exact ⟨by decide, (reduce_correct one).mpr ⟨h.1, [true], rfl, by simp [one]⟩⟩

-- The formula `x₀ ∧ ¬x₀` gives a graph of the class on 114 vertices that is not monopolar.
example : (reduce two).1 = 114 ∧ WellFormed (reduce two) ∧ ¬ MonopolarityFeasible (reduce two) := by
  have h := (okay_iff two).mp (by decide)
  have hw : WellFormed (reduce two) := by
    rw [show reduce two = emit (rows two) from ite_eq_left (by decide)]
    exact (emit_correct (rows_good h.1 h.2)).1
  refine ⟨by decide, hw, fun hf => ?_⟩
  obtain ⟨-, s, -, hs⟩ := (reduce_correct two).mp ⟨hw, hf⟩
  simp [two] at hs

-- The test rejects a drawing with two legs at one point above the line, and a formula with an empty
-- clause.
example : okay (2, [[(0, true)], [(0, true)]], [(0, 0), (1, 1)], [1, 1], [[0], [0]]) = false ∧
    okay (0, [[]], [], [1], [[]]) = false := by decide

-- One map handles a satisfiable formula, an unsatisfiable one and an undecodable bit string.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    monopolarityC4ToC8FreePlanarSubcubicDec (f (encodeCNF [[(0, true)]])) = true ∧
    monopolarityC4ToC8FreePlanarSubcubicDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    monopolarityC4ToC8FreePlanarSubcubicDec (f [false, false]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_monopolarityC4ToC8FreePlanarSubcubic
  refine ⟨f, hf, ?_⟩
  simp only [← h, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rw [Bool.eq_false_iff, Ne, satDec_encodeCNF]
  simp [CNFSat]

end CSLibExtTest.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubicHardness
