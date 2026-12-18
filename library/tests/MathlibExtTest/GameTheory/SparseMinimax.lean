/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SparseMinimax
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

open MathlibExt.GameTheory.SparseMinimax MathlibExt.GameTheory.ZeroSumLP Convexity Matrix

private def board : Matrix (Fin 2) (Fin 2) ℝ := !![3,-1; -1,3]
private noncomputable def fair : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1/2) (by intro; norm_num) (by norm_num [Fin.sum_univ_two])

private theorem value : matrixGameValue board = 1 := by
  apply (matrixGameValue_eq_of_certificate fair fair ?_ ?_).1
  · intro j; fin_cases j <;> norm_num [board,fair,vecMul,dotProduct,Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [board,fair,mulVec,dotProduct,Fin.sum_univ_two]

-- With an allowable error of one, nine equally likely draws suffice. One cannot replace
-- the resulting distribution by a single pure row.
example : (∃ s : Fin 9 → Fin 2, ∀ j, 0 < (∑ t, board (s t) j) / 9) ∧
    ¬ ∃ i, ∀ j, 0 ≤ board i j := by
  have h : Real.log 2 < 2 * (9 : ℝ) * (1/4)^2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨⟨s,hs⟩,_⟩ := exists_uniform_security_strict (by decide) (by decide) (by decide : 0 < 9)
    (by decide : 0 < 9) board (by norm_num : (-1 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1/4)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [board])
    (by simpa using h) (by simpa using h)
  refine ⟨⟨s,fun j => ?_⟩,?_⟩
  · have bound := hs j
    rw [value] at bound
    norm_num at bound ⊢; exact bound
  · rintro ⟨i,hi⟩; fin_cases i
    · exact (by norm_num [board] : ¬0 ≤ board 0 1) (hi 1)
    · exact (by norm_num [board] : ¬0 ≤ board 1 0) (hi 0)
