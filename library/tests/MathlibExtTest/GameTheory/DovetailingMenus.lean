/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DovetailingMenus
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

open Finset Matrix Convexity MathlibExt.GameTheory.ZeroSumLP MathlibExt.GameTheory.Dovetailing

private def A : Matrix (Fin 2) (Fin 3) ℝ := !![0, 4, 1; 4, 0, 3]
private noncomputable def fairRow : StdSimplex ℝ (Fin 2) :=
  .ofWeights (fun _ => 1/2) (by intro; norm_num) (by norm_num [Fin.sum_univ_two])
private noncomputable def fairCol : StdSimplex ℝ (Fin 3) :=
  .ofWeights ![1/2, 1/2, 0] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])

private theorem valA : matrixGameValue A = 2 := by
  apply (matrixGameValue_eq_of_certificate fairRow fairCol ?_ ?_).1
  · intro j; fin_cases j <;> norm_num [A,fairRow,vecMul,dotProduct,Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [A,fairCol,mulVec,dotProduct,Fin.sum_univ_succ]

-- Both pure rows are necessary at this positive accuracy. The list is a menu of
-- contingent responses; there is no requirement to use every entry equally often.
example : (∃ S : Finset (Fin 2), S.card ≤ 2 ∧ ∀ j, ∃ i ∈ S, (1 / 2 : ℝ) ≤ A i j) ∧
    ¬∃ i, ∀ j, (1 / 2 : ℝ) ≤ A i j := by
  obtain ⟨⟨S,sz,h⟩,_⟩ := exists_dovetailing_menus (by decide) (by decide)
    (by decide : 0 < 2) (by decide : 0 < 2) A (a := 0) (b := 4) (ε := 3/4)
    (by norm_num) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A])
    (by norm_num) (by norm_num)
  refine ⟨⟨S,sz,fun j => ?_⟩,?_⟩
  · obtain ⟨i,hi,good⟩ := h j; rw [valA] at good; norm_num at good
    exact ⟨i,hi,good⟩
  · rintro ⟨i,hi⟩; fin_cases i
    · exact (by norm_num [A] : ¬(1 / 2 : ℝ) ≤ A 0 0) (hi 0)
    · exact (by norm_num [A] : ¬(1 / 2 : ℝ) ≤ A 1 1) (hi 1)
