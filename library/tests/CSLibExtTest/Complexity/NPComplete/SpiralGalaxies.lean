/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SpiralGalaxies
import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Completeness
import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Hardness
import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Membership
import CSLibExt.Complexity.NPComplete.SpiralGalaxies.Soundness

/-! # Tests for the NP-completeness of SPIRAL GALAXIES and for the puzzle of a matrix -/

namespace MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies

open MatrixPuzzle

-- The theorem statement, with its exact type.
example :
    spiralGalaxiesDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L spiralGalaxiesDec :=
  spiralGalaxies_npComplete

example : spiralGalaxiesDec ∈ Cslib.Complexity.NP := spiralGalaxies_mem_NP

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec spiralGalaxiesDec :=
  satDec_polyManyOneRed_spiralGalaxies

/-- The puzzle of the smallest matrix whose column has a true entry, in the first row. -/
example : WellFormed (puzzle (fun i _ => i == 0) (2 * 1) 1) ∧
    SpiralGalaxiesFeasible (puzzle (fun i _ => i == 0) (2 * 1) 1) :=
  ⟨wellFormed_board (by decide) (by decide),
    feasible_of_rows (n := 1) (fun i => i == 0) (by decide) (by decide)⟩

/-- A column without a true entry makes the puzzle unsolvable. -/
example : ¬ SpiralGalaxiesFeasible (puzzle (fun _ _ => false) (2 * 1) 1) := fun h => by
  obtain ⟨t, -, ht⟩ := exists_rows_of_feasible (n := 1) (by decide) h
  obtain ⟨i, -, hi, -⟩ := ht 0 (by decide)
  exact absurd hi (by decide)

/-- Two columns that need the first and the second of two joined rows make the puzzle
unsolvable. -/
example : ¬ SpiralGalaxiesFeasible (puzzle (fun i j => i == j) (2 * 1) 2) := fun h => by
  obtain ⟨t, hturn, ht⟩ := exists_rows_of_feasible (n := 1) (by decide) h
  obtain ⟨i, -, hi, h₀⟩ := ht 0 (by decide)
  obtain ⟨j, -, hj, h₁⟩ := ht 1 (by decide)
  obtain rfl : i = 0 := by simpa using hi
  obtain rfl : j = 1 := by simpa using hj
  have := hturn 0 (by decide)
  simp_all

/-- Without a solution, no owner map exists: a board whose only centre is at a corner. -/
example : ¬ SpiralGalaxiesFeasible (board 1 1 fun a b => a == 0 && b == 0) := fun h => by
  obtain ⟨o, h₁, -, h₃, -⟩ := exists_owner h
  obtain ⟨-, -, hm⟩ := h₁ 0 0 (by decide) (by decide)
  obtain ⟨r, c, -, -, hr, -, -⟩ := h₃ 0 0 (o 0 0).1 (o 0 0).2 (by decide) (by decide) rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  omega

end MetaMathlibExt.Complexity.NPComplete.SpiralGalaxies
