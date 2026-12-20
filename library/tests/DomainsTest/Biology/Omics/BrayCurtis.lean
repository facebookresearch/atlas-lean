/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.BrayCurtis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.BrayCurtis

open MeasureTheory WantedExt.Biology.BrayCurtisWanted

-- Overlapping abundances on two types: the dissimilarity is strictly between zero and one.
example : MathlibExt.Probability.TotalVariationDistance.totalVariationDist
    (relativeAbundance ![1, 3] 4 : Measure (Fin 2))
    (relativeAbundance ![2, 2] 4 : Measure (Fin 2)) = 1 / 4 := by
  have hx : ∀ i, 0 ≤ (![1, 3] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hy : ∀ i, 0 ≤ (![2, 2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hxc : (∑ i, (![1, 3] : Fin 2 → ℝ) i) = 4 := by
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hyc : (∑ i, (![2, 2] : Fin 2 → ℝ) i) = 4 := by
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h := brayCurtis_eq_totalVariationDist_relativeAbundance ![1, 3] ![2, 2] hx hy 4
    (by norm_num) hxc hyc
  rw [← h]
  unfold MathlibExt.Probability.brayCurtis
  norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

-- Disjoint supports on two types: the dissimilarity attains its maximum of one.
example : MathlibExt.Probability.TotalVariationDistance.totalVariationDist
    (relativeAbundance ![4, 0] 4 : Measure (Fin 2))
    (relativeAbundance ![0, 4] 4 : Measure (Fin 2)) = 1 := by
  have hx : ∀ i, 0 ≤ (![4, 0] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hy : ∀ i, 0 ≤ (![0, 4] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hxc : (∑ i, (![4, 0] : Fin 2 → ℝ) i) = 4 := by
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hyc : (∑ i, (![0, 4] : Fin 2 → ℝ) i) = 4 := by
    norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h := brayCurtis_eq_totalVariationDist_relativeAbundance ![4, 0] ![0, 4] hx hy 4
    (by norm_num) hxc hyc
  rw [← h]
  unfold MathlibExt.Probability.brayCurtis
  norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

end DomainsTest.Biology.BrayCurtis
