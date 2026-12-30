/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HiroimonoHardness
import CSLibExt.Complexity.NPComplete.HiroimonoMemNP

/-! # Tests for the reduction from 3SAT to HIROIMONO -/

namespace CSLibExtTest.Complexity.NPComplete.HiroimonoHardness

open Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Hiroimono

-- Hardness and membership concern the same decision problem.
example : NPComplete hiroimonoDec :=
  NPComplete.mk hiroimono_mem_NP
    (NPHard.of_polyManyOneRed sat3Dec_npHard sat3Dec_polyManyOneRed_hiroimono)

/-! ### Puzzles of small formulas -/

-- One variable and one clause with one literal: `11` stones on runs, `12` on links, `6` on turns.
example : (board 1 [[(0, true)]]).length = 29 := by decide

-- A satisfiable formula gives a solvable puzzle, whichever literal is true.
example : HiroimonoFeasible (board 1 [[(0, true)]]) :=
  (board_correct (by simp) (by simp)).2.2 ⟨fun _ => true, by simp⟩

example : HiroimonoFeasible (board 2 [[(0, false), (1, true)], [(0, true), (1, true)]]) :=
  (board_correct (by simp) (by decide)).2.2 ⟨fun i => decide (i = 1), by simp⟩

-- Contradictory clauses and a clause without literals give unsolvable puzzles.
example : ¬ HiroimonoFeasible (board 1 [[(0, true)], [(0, false)]]) := by
  rw [(board_correct (by simp) (by simp)).2]
  rintro ⟨σ, hσ⟩
  simp at hσ

example : ¬ HiroimonoFeasible (board 1 [[]]) := by
  rw [(board_correct (by simp) (by simp)).2]
  simp

/-! ### Puzzles of small graphs -/

-- The graph without edges still gives a well-formed puzzle.
example : WellFormed (puzzle []) :=
  (board_correct (by simp [formula, occurrences]) (formula_good (by simp))).1

-- A triangle is 3-colorable.
example : HiroimonoFeasible (puzzle [(0, 1), (1, 2), (0, 2)]) := by
  rw [puzzle, (board_correct (by simp [formula, occurrences]) (formula_good (by decide))).2,
    formula_sat]
  exact ⟨fun v => if v = 0 then 0 else if v = 1 then 1 else 2, by simp [ColProper]⟩

-- The complete graph on four vertices is not.
example : ¬ HiroimonoFeasible (puzzle [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  rw [puzzle, (board_correct (by simp [formula, occurrences]) (formula_good (by decide))).2,
    formula_sat]
  rintro ⟨c, hc⟩
  have h : ∀ a b d e : Fin 3, ¬ (a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e) := by decide
  exact h (c 0) (c 1) (c 2) (c 3) (by simpa [ColProper] using hc)

/-! ### The reduction on bit strings -/

-- One reduction accepts a satisfiable formula and rejects a contradiction and a malformed input.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    hiroimonoDec (f (encodeCNF [[(0, true), (1, false)]])) = true ∧
    hiroimonoDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    hiroimonoDec (f []) = false := by
  classical
  obtain ⟨f, hf, h⟩ := sat3Dec_polyManyOneRed_hiroimono
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h, sat3Dec]
  · rw [decide_eq_true_eq]
    exact ⟨_, rfl, rfl, fun _ => true, by simp⟩
  · rw [decide_eq_false_iff_not]
    rintro ⟨φ, he, -, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simp at hv
  · rw [decide_eq_false_iff_not]
    exact fun ⟨φ, he, _⟩ => encodeCNF_ne_nil φ he

end CSLibExtTest.Complexity.NPComplete.HiroimonoHardness
