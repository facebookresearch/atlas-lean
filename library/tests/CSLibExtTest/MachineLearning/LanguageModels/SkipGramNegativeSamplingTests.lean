/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.SkipGramNegativeSampling
import Mathlib.Tactic

/-! # Tests for skip-gram with negative sampling

Two words and two contexts:

* with the counts $2, 1$ on the first row and $1, 2$ on the second and $k = 1$, the maximizer has
  the entries $\log(4/3)$ on the diagonal and $\log(2/3)$ elsewhere and rank $2$, so embeddings of
  dimension $1$ do not reach the maximum;
* with the counts $1, 0$ on the first row and $1, 1$ on the second, every marginal is positive but
  no maximizer exists.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.MachineLearning.SkipGram

open Cslib.MachineLearning.SkipGram Real Matrix

-- the counts with a positive table
private def table : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 2]]

-- its maximizer
private lemma shiftedPMI_table :
    shiftedPMI 1 table = !![log (4 / 3), log (2 / 3); log (2 / 3), log (4 / 3)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [shiftedPMI, table, Fin.sum_univ_two]

/-- With the counts $2, 1$ on the first row and $1, 2$ on the second and $k = 1$, the maximizer has
the entries $\log(4/3)$ and $\log(2/3)$, and embeddings of dimension $1$ do not reach it. -/
example : (∀ y, objective 1 table y ≤ objective 1 table
      !![log (4 / 3), log (2 / 3); log (2 / 3), log (4 / 3)]) ∧
    ¬ ∃ (V : Matrix (Fin 2) (Fin 1) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ),
      ∀ y, objective 1 table y ≤ objective 1 table (V * Uᵀ) := by
  have hpos : ∀ w c, 0 < table w c := by
    intro w c; fin_cases w <;> fin_cases c <;> norm_num [table]
  refine ⟨(isMax_iff one_pos hpos _).2 shiftedPMI_table.symm, fun h => ?_⟩
  have hrank := (exists_embedding_iff one_pos hpos 1).1 h
  rw [shiftedPMI_table] at hrank
  -- the determinant is `log (8/9) * log 2`, which is not zero
  have hdet : (!![log (4 / 3), log (2 / 3); log (2 / 3), log (4 / 3)]).det ≠ 0 := by
    rw [det_fin_two_of]
    have h1 : log (4 / 3) * log (4 / 3) - log (2 / 3) * log (2 / 3) =
        log (8 / 9) * log 2 := by
      have ha : log (8 / 9) = log (4 / 3) + log (2 / 3) := by
        rw [← log_mul (by norm_num) (by norm_num)]; norm_num
      have hb : log 2 = log (4 / 3) - log (2 / 3) := by
        rw [← log_div (by norm_num) (by norm_num)]; norm_num
      rw [ha, hb]
      ring
    rw [h1]
    refine mul_ne_zero ?_ ?_
    · exact (log_neg (by norm_num) (by norm_num)).ne
    · exact (log_pos (by norm_num)).ne'
  have := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
  rw [this, Fintype.card_fin] at hrank
  omega

-- the counts with a zero
private def holed : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 1]]

/-- With the counts $1, 0$ on the first row and $1, 1$ on the second, every marginal is positive but
no maximizer exists. -/
example : ¬ ∃ x, ∀ y, objective 1 holed y ≤ objective 1 holed x := by
  rw [exists_isMax_iff one_pos]
  · intro h
    have := h 0 1
    norm_num [holed] at this
  · intro w c; fin_cases w <;> fin_cases c <;> norm_num [holed]
  · intro w; fin_cases w <;> norm_num [holed, Fin.sum_univ_two]
  · intro c; fin_cases c <;> norm_num [holed, Fin.sum_univ_two]

end CSLibExtTest.MachineLearning.SkipGram
