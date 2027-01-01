/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NPuzzleShortestSolutionNPuzzleShortestSolutionMemNP
import Mathlib.Tactic.FinCases

/-! # Tests for shortest sliding-puzzle solutions -/

namespace CSLibExtTest.Complexity.NPComplete.NPuzzleShortestSolutionNPuzzleShortestSolutionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.NPuzzleShortestSolution

private def oneSlide (k : ℕ) : NPuzzleShortestSolutionInstance :=
  (2, [[0, 1], [2, 3]], [[1, 0], [2, 3]], k)

private theorem oneSlide_wellFormed (k : ℕ) : WellFormed (oneSlide k) := by
  dsimp only [WellFormed, oneSlide]
  refine ⟨by decide, rfl, ?_, by decide, rfl, ?_, by decide⟩ <;> simp

private theorem oneSlide_move :
    Move 2 (config 2 (oneSlide 1).2.1) (config 2 (oneSlide 1).2.2.1) := by
  refine ⟨(0, 0), (0, 1), ?_, rfl, ?_⟩
  · exact SimpleGraph.boxProd_adj_right.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  · funext c
    obtain ⟨r, c⟩ := c
    fin_cases r <;> fin_cases c <;> decide

private theorem oneSlide_accepts : nPuzzleShortestSolutionDec (bitEncode (oneSlide 1)) = true := by
  have h : NPuzzleShortestSolutionFeasible (oneSlide 1) := by
    refine ⟨1, le_rfl,
      fun j => if j = 0 then config 2 (oneSlide 1).2.1 else config 2 (oneSlide 1).2.2.1,
      rfl, rfl, ?_⟩
    intro j hj
    change j < 1 at hj
    have : j = 0 := by omega
    subst j
    exact oneSlide_move
  simp [nPuzzleShortestSolutionDec, oneSlide_wellFormed, h]

example : nPuzzleShortestSolutionDec (bitEncode (oneSlide 0)) = false := by
  have h : ¬ NPuzzleShortestSolutionFeasible (oneSlide 0) := by
    rintro ⟨m, hm, f, hs, ht, _⟩
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    have hcell := congrFun (hs.symm.trans ht) ((0, 0) : Fin 2 × Fin 2)
    change (0 : ℕ) = 1 at hcell
    omega
  simp [nPuzzleShortestSolutionDec, h]

example : nPuzzleShortestSolutionDec
    (bitEncode ((2, [[0, 1], [0, 3]], [[1, 0], [2, 3]], 6) :
      NPuzzleShortestSolutionInstance)) = false := by
  have h : ¬ WellFormed ((2, [[0, 1], [0, 3]], [[1, 0], [2, 3]], 6) :
      NPuzzleShortestSolutionInstance) := fun hw => (by decide : ¬ [0, 1, 0, 3].Perm
        (List.range 4)) hw.2.2.2.1
  simp [nPuzzleShortestSolutionDec, h]

example : ∃ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    Cslib.Complexity.IsPolyTime R ∧ ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode (oneSlide 1)).length ∧ R (bitEncode (oneSlide 1), w) := by
  obtain ⟨p, R, hR, h⟩ := nPuzzleShortestSolution_mem_NP
  exact ⟨p, R, hR, (h _).mp oneSlide_accepts⟩

example : nPuzzleShortestSolutionDec [true] = false := by
  have h : bitDecode (α := NPuzzleShortestSolutionInstance) [true] = none := rfl
  simp [nPuzzleShortestSolutionDec, h]

end CSLibExtTest.Complexity.NPComplete.NPuzzleShortestSolutionNPuzzleShortestSolutionMemNP
