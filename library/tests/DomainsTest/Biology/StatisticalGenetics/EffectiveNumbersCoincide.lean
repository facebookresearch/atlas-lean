/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.EffectiveNumbersCoincide
import Domains.Biology.StatisticalGenetics.LDScore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.Statistics.GaussianGraphicalModel

/-!
# Tests for effective numbers of genes and of experiments

Uses `effectiveNumbers_coincide` on two doubly standardized instances. The `2 × 2`
alternating-sign matrix is a degenerate boundary case with off-diagonal correlations
`±1`. The `4 × 6` sign matrix has `p ≠ n`: every gene-gene off-diagonal correlation
is `-1 / 3`, while the experiment-experiment off-diagonal correlations are `0` or
`-1`, with three experiment pairs perfectly anti-correlated. On it `α̂² = 1 / 9`,
`ĉ² = 1 / 5` and both effective numbers are `3`.
Both Eq. (6) and the coincidence of the effective numbers hold on each instance.
-/

namespace DomainsTest.Biology.StatisticalGenetics.EffectiveNumbersCoincide

open WantedExt.Biology.StatisticalGenetics.EffectiveNumbersCoincideWanted
  (DoublyStandardized alphahatSq chatSq pEff nEff effectiveNumbers_coincide)
open MathlibExt.Biology.StatisticalGenetics.LDScore (IsStandardized)
open MathlibExt.Probability.Statistics.GaussianGraphicalModel (sampleCov)

/-- The `2 × 2` alternating-sign matrix: `1` on the diagonal, `-1` off it. Every row
and column has mean `0` and sum of squares `2`, so it is doubly standardized. It is a
degenerate boundary case: every off-diagonal correlation is `±1`. -/
def Xtest : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else -1

/-- The four entries of the test instance. -/
private theorem Xtest_entries :
    Xtest 0 0 = (1 : ℝ) ∧ Xtest 0 1 = (-1 : ℝ) ∧ Xtest 1 0 = (-1 : ℝ)
      ∧ Xtest 1 1 = (1 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Xtest_doublyStandardized : DoublyStandardized Xtest := by
  obtain ⟨e00, e01, e10, e11⟩ := Xtest_entries
  constructor
  · show IsStandardized Xtest
    intro k
    fin_cases k
    · simp only [Fin.mk_zero, Fin.sum_univ_two, e00, e10]
      constructor <;> norm_num
    · simp only [Fin.mk_one, Fin.sum_univ_two, e01, e11]
      constructor <;> norm_num
  · show IsStandardized Xtest.transpose
    intro k
    fin_cases k
    · simp only [Matrix.transpose_apply, Fin.mk_zero, Fin.sum_univ_two, e00, e01]
      constructor <;> norm_num
    · simp only [Matrix.transpose_apply, Fin.mk_one, Fin.sum_univ_two, e10, e11]
      constructor <;> norm_num

/-- On the test instance, Eq. (6) holds. -/
theorem Xtest_eq6 : alphahatSq Xtest
    = ((2 : ℝ) * (1 + chatSq Xtest * ((2 : ℝ) - 1)) - (2 : ℝ)) /
      ((2 : ℝ) * ((2 : ℝ) - 1)) := by
  simpa using
    (effectiveNumbers_coincide 2 2 le_rfl le_rfl Xtest Xtest_doublyStandardized).1

/-- On the test instance, the effective numbers coincide. -/
theorem Xtest_effectiveNumbers : pEff Xtest = nEff Xtest :=
  (effectiveNumbers_coincide 2 2 le_rfl le_rfl Xtest Xtest_doublyStandardized).2

/-- On the `2 × 2` instance, an off-diagonal gene-gene correlation is `-1`, the
degenerate boundary value. -/
theorem Xtest_geneCorr_boundary :
    sampleCov (fun j i => Xtest i j) 0 1 = (-1 : ℝ) := by
  obtain ⟨e00, e01, e10, e11⟩ := Xtest_entries
  unfold sampleCov
  simp only [Matrix.smul_apply, smul_eq_mul]
  have h1 : ((∑ s, Matrix.vecMulVec ((fun j i => Xtest i j) s)
      ((fun j i => Xtest i j) s)) 0)
      = (∑ s, Matrix.vecMulVec ((fun j i => Xtest i j) s)
        ((fun j i => Xtest i j) s) 0) := Finset.sum_apply 0 Finset.univ _
  rw [h1]
  have h2 : ((∑ s, Matrix.vecMulVec ((fun j i => Xtest i j) s)
      ((fun j i => Xtest i j) s) 0) 1)
      = (∑ s, Xtest 0 s * Xtest 1 s) := by
    simp only [Finset.sum_apply, Matrix.vecMulVec_apply]
  rw [h2, Fin.sum_univ_two, e00, e10, e01, e11]
  norm_num

/-- The `4 × 6` sign matrix, with rows `(1,1,1,-1,-1,-1)`, `(1,-1,-1,-1,1,1)`,
`(-1,1,-1,1,-1,1)` and `(-1,-1,1,1,1,-1)`. Every row sums to `0` with sum of
squares `6` and every column sums to `0` with sum of squares `4`, so it is doubly
standardized, with `p ≠ n`: every gene-gene off-diagonal correlation is `-1 / 3`,
and the experiment-experiment off-diagonal correlations are `0` or `-1`. -/
def X46 : Matrix (Fin 4) (Fin 6) ℝ := fun i j =>
  if i = 0 then (if j = 0 then 1 else if j = 1 then 1 else if j = 2 then 1
    else if j = 3 then -1 else if j = 4 then -1 else -1)
  else if i = 1 then (if j = 0 then 1 else if j = 1 then -1 else if j = 2 then -1
    else if j = 3 then -1 else if j = 4 then 1 else 1)
  else if i = 2 then (if j = 0 then -1 else if j = 1 then 1 else if j = 2 then -1
    else if j = 3 then 1 else if j = 4 then -1 else 1)
  else (if j = 0 then -1 else if j = 1 then -1 else if j = 2 then 1
    else if j = 3 then 1 else if j = 4 then 1 else -1)

/-- The entries of row `0` of the `4 × 6` instance. -/
private theorem X46_row0 : X46 0 0 = (1 : ℝ) ∧ X46 0 1 = (1 : ℝ)
    ∧ X46 0 2 = (1 : ℝ) ∧ X46 0 3 = (-1 : ℝ) ∧ X46 0 4 = (-1 : ℝ)
    ∧ X46 0 5 = (-1 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The entries of row `1` of the `4 × 6` instance. -/
private theorem X46_row1 : X46 1 0 = (1 : ℝ) ∧ X46 1 1 = (-1 : ℝ)
    ∧ X46 1 2 = (-1 : ℝ) ∧ X46 1 3 = (-1 : ℝ) ∧ X46 1 4 = (1 : ℝ)
    ∧ X46 1 5 = (1 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The entries of row `2` of the `4 × 6` instance. -/
private theorem X46_row2 : X46 2 0 = (-1 : ℝ) ∧ X46 2 1 = (1 : ℝ)
    ∧ X46 2 2 = (-1 : ℝ) ∧ X46 2 3 = (1 : ℝ) ∧ X46 2 4 = (-1 : ℝ)
    ∧ X46 2 5 = (1 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The entries of row `3` of the `4 × 6` instance. -/
private theorem X46_row3 : X46 3 0 = (-1 : ℝ) ∧ X46 3 1 = (-1 : ℝ)
    ∧ X46 3 2 = (1 : ℝ) ∧ X46 3 3 = (1 : ℝ) ∧ X46 3 4 = (1 : ℝ)
    ∧ X46 3 5 = (-1 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The entries of column `0` of the `4 × 6` instance. -/
private theorem X46_col0 : X46 0 0 = (1 : ℝ) ∧ X46 1 0 = (1 : ℝ)
    ∧ X46 2 0 = (-1 : ℝ) ∧ X46 3 0 = (-1 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The entries of column `1` of the `4 × 6` instance. -/
private theorem X46_col1 : X46 0 1 = (1 : ℝ) ∧ X46 1 1 = (-1 : ℝ)
    ∧ X46 2 1 = (1 : ℝ) ∧ X46 3 1 = (-1 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The entries of column `2` of the `4 × 6` instance. -/
private theorem X46_col2 : X46 0 2 = (1 : ℝ) ∧ X46 1 2 = (-1 : ℝ)
    ∧ X46 2 2 = (-1 : ℝ) ∧ X46 3 2 = (1 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The entries of column `3` of the `4 × 6` instance. -/
private theorem X46_col3 : X46 0 3 = (-1 : ℝ) ∧ X46 1 3 = (-1 : ℝ)
    ∧ X46 2 3 = (1 : ℝ) ∧ X46 3 3 = (1 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The entries of column `4` of the `4 × 6` instance. -/
private theorem X46_col4 : X46 0 4 = (-1 : ℝ) ∧ X46 1 4 = (1 : ℝ)
    ∧ X46 2 4 = (-1 : ℝ) ∧ X46 3 4 = (1 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The entries of column `5` of the `4 × 6` instance. -/
private theorem X46_col5 : X46 0 5 = (-1 : ℝ) ∧ X46 1 5 = (1 : ℝ)
    ∧ X46 2 5 = (1 : ℝ) ∧ X46 3 5 = (-1 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Gene-gene entries of the `4 × 6` instance as scaled row inner products. -/
private theorem sampleCov_sum_gene (a b : Fin 4) :
    sampleCov (fun j i => X46 i j) a b = (6 : ℝ)⁻¹ * ∑ s, X46 a s * X46 b s := by
  simp only [sampleCov, Matrix.smul_apply, smul_eq_mul]
  have h1 : ((∑ s, Matrix.vecMulVec ((fun j i => X46 i j) s)
      ((fun j i => X46 i j) s)) a)
      = (∑ s, Matrix.vecMulVec ((fun j i => X46 i j) s)
        ((fun j i => X46 i j) s) a) := Finset.sum_apply a Finset.univ _
  rw [h1]
  have h2 : ((∑ s, Matrix.vecMulVec ((fun j i => X46 i j) s)
      ((fun j i => X46 i j) s) a) b)
      = (∑ s, X46 a s * X46 b s) := by
    simp only [Finset.sum_apply, Matrix.vecMulVec_apply]
  rw [h2]
  congr 1

/-- Experiment-experiment entries of the `4 × 6` instance as scaled column inner
products. -/
private theorem sampleCov_sum_exp (a b : Fin 6) :
    sampleCov (fun i j => X46 i j) a b = (4 : ℝ)⁻¹ * ∑ s, X46 s a * X46 s b := by
  simp only [sampleCov, Matrix.smul_apply, smul_eq_mul]
  have h1 : ((∑ s, Matrix.vecMulVec ((fun i j => X46 i j) s)
      ((fun i j => X46 i j) s)) a)
      = (∑ s, Matrix.vecMulVec ((fun i j => X46 i j) s)
        ((fun i j => X46 i j) s) a) := Finset.sum_apply a Finset.univ _
  rw [h1]
  have h2 : ((∑ s, Matrix.vecMulVec ((fun i j => X46 i j) s)
      ((fun i j => X46 i j) s) a) b)
      = (∑ s, X46 s a * X46 s b) := by
    simp only [Finset.sum_apply, Matrix.vecMulVec_apply]
  rw [h2]
  congr 1

theorem X46_doublyStandardized : DoublyStandardized X46 := by
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  obtain ⟨r00, r01, r02, r03, r04, r05⟩ := X46_row0
  obtain ⟨r10, r11, r12, r13, r14, r15⟩ := X46_row1
  obtain ⟨r20, r21, r22, r23, r24, r25⟩ := X46_row2
  obtain ⟨r30, r31, r32, r33, r34, r35⟩ := X46_row3
  constructor
  · show IsStandardized X46
    intro k
    fin_cases k
    · change ∑ i, X46 i 0 = 0 ∧ ∑ i, X46 i 0 ^ 2 = ((4 : ℕ) : ℝ)
      simp only [Fin.sum_univ_four, c00, c10, c20, c30]
      constructor <;> norm_num
    · change ∑ i, X46 i 1 = 0 ∧ ∑ i, X46 i 1 ^ 2 = ((4 : ℕ) : ℝ)
      simp only [Fin.sum_univ_four, c01, c11, c21, c31]
      constructor <;> norm_num
    · change ∑ i, X46 i 2 = 0 ∧ ∑ i, X46 i 2 ^ 2 = ((4 : ℕ) : ℝ)
      simp only [Fin.sum_univ_four, c02, c12, c22, c32]
      constructor <;> norm_num
    · change ∑ i, X46 i 3 = 0 ∧ ∑ i, X46 i 3 ^ 2 = ((4 : ℕ) : ℝ)
      simp only [Fin.sum_univ_four, c03, c13, c23, c33]
      constructor <;> norm_num
    · change ∑ i, X46 i 4 = 0 ∧ ∑ i, X46 i 4 ^ 2 = ((4 : ℕ) : ℝ)
      simp only [Fin.sum_univ_four, c04, c14, c24, c34]
      constructor <;> norm_num
    · change ∑ i, X46 i 5 = 0 ∧ ∑ i, X46 i 5 ^ 2 = ((4 : ℕ) : ℝ)
      simp only [Fin.sum_univ_four, c05, c15, c25, c35]
      constructor <;> norm_num
  · show IsStandardized X46.transpose
    intro k
    fin_cases k
    · change ∑ i, X46.transpose i 0 = 0
          ∧ ∑ i, X46.transpose i 0 ^ 2 = ((6 : ℕ) : ℝ)
      simp only [Matrix.transpose_apply, Fin.sum_univ_six,
        r00, r01, r02, r03, r04, r05]
      constructor <;> norm_num
    · change ∑ i, X46.transpose i 1 = 0
          ∧ ∑ i, X46.transpose i 1 ^ 2 = ((6 : ℕ) : ℝ)
      simp only [Matrix.transpose_apply, Fin.sum_univ_six,
        r10, r11, r12, r13, r14, r15]
      constructor <;> norm_num
    · change ∑ i, X46.transpose i 2 = 0
          ∧ ∑ i, X46.transpose i 2 ^ 2 = ((6 : ℕ) : ℝ)
      simp only [Matrix.transpose_apply, Fin.sum_univ_six,
        r20, r21, r22, r23, r24, r25]
      constructor <;> norm_num
    · change ∑ i, X46.transpose i 3 = 0
          ∧ ∑ i, X46.transpose i 3 ^ 2 = ((6 : ℕ) : ℝ)
      simp only [Matrix.transpose_apply, Fin.sum_univ_six,
        r30, r31, r32, r33, r34, r35]
      constructor <;> norm_num

private theorem X46_g00 : sampleCov (fun j i => X46 i j) 0 0 = 1 := by
  obtain ⟨r00, r01, r02, r03, r04, r05⟩ := X46_row0
  simp only [sampleCov_sum_gene, Fin.sum_univ_six, r00, r01, r02, r03, r04, r05]
  norm_num

private theorem X46_g01 : sampleCov (fun j i => X46 i j) 0 1 = -1 / 3 := by
  obtain ⟨r00, r01, r02, r03, r04, r05⟩ := X46_row0
  obtain ⟨r10, r11, r12, r13, r14, r15⟩ := X46_row1
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r00, r01, r02, r03, r04, r05, r10, r11, r12, r13, r14, r15]
  norm_num

private theorem X46_g02 : sampleCov (fun j i => X46 i j) 0 2 = -1 / 3 := by
  obtain ⟨r00, r01, r02, r03, r04, r05⟩ := X46_row0
  obtain ⟨r20, r21, r22, r23, r24, r25⟩ := X46_row2
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r00, r01, r02, r03, r04, r05, r20, r21, r22, r23, r24, r25]
  norm_num

private theorem X46_g03 : sampleCov (fun j i => X46 i j) 0 3 = -1 / 3 := by
  obtain ⟨r00, r01, r02, r03, r04, r05⟩ := X46_row0
  obtain ⟨r30, r31, r32, r33, r34, r35⟩ := X46_row3
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r00, r01, r02, r03, r04, r05, r30, r31, r32, r33, r34, r35]
  norm_num

private theorem X46_g10 : sampleCov (fun j i => X46 i j) 1 0 = -1 / 3 := by
  obtain ⟨r10, r11, r12, r13, r14, r15⟩ := X46_row1
  obtain ⟨r00, r01, r02, r03, r04, r05⟩ := X46_row0
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r00, r01, r02, r03, r04, r05, r10, r11, r12, r13, r14, r15]
  norm_num

private theorem X46_g11 : sampleCov (fun j i => X46 i j) 1 1 = 1 := by
  obtain ⟨r10, r11, r12, r13, r14, r15⟩ := X46_row1
  simp only [sampleCov_sum_gene, Fin.sum_univ_six, r10, r11, r12, r13, r14, r15]
  norm_num

private theorem X46_g12 : sampleCov (fun j i => X46 i j) 1 2 = -1 / 3 := by
  obtain ⟨r10, r11, r12, r13, r14, r15⟩ := X46_row1
  obtain ⟨r20, r21, r22, r23, r24, r25⟩ := X46_row2
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r10, r11, r12, r13, r14, r15, r20, r21, r22, r23, r24, r25]
  norm_num

private theorem X46_g13 : sampleCov (fun j i => X46 i j) 1 3 = -1 / 3 := by
  obtain ⟨r10, r11, r12, r13, r14, r15⟩ := X46_row1
  obtain ⟨r30, r31, r32, r33, r34, r35⟩ := X46_row3
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r10, r11, r12, r13, r14, r15, r30, r31, r32, r33, r34, r35]
  norm_num

private theorem X46_g20 : sampleCov (fun j i => X46 i j) 2 0 = -1 / 3 := by
  obtain ⟨r20, r21, r22, r23, r24, r25⟩ := X46_row2
  obtain ⟨r00, r01, r02, r03, r04, r05⟩ := X46_row0
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r00, r01, r02, r03, r04, r05, r20, r21, r22, r23, r24, r25]
  norm_num

private theorem X46_g21 : sampleCov (fun j i => X46 i j) 2 1 = -1 / 3 := by
  obtain ⟨r20, r21, r22, r23, r24, r25⟩ := X46_row2
  obtain ⟨r10, r11, r12, r13, r14, r15⟩ := X46_row1
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r10, r11, r12, r13, r14, r15, r20, r21, r22, r23, r24, r25]
  norm_num

private theorem X46_g22 : sampleCov (fun j i => X46 i j) 2 2 = 1 := by
  obtain ⟨r20, r21, r22, r23, r24, r25⟩ := X46_row2
  simp only [sampleCov_sum_gene, Fin.sum_univ_six, r20, r21, r22, r23, r24, r25]
  norm_num

private theorem X46_g23 : sampleCov (fun j i => X46 i j) 2 3 = -1 / 3 := by
  obtain ⟨r20, r21, r22, r23, r24, r25⟩ := X46_row2
  obtain ⟨r30, r31, r32, r33, r34, r35⟩ := X46_row3
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r20, r21, r22, r23, r24, r25, r30, r31, r32, r33, r34, r35]
  norm_num

private theorem X46_g30 : sampleCov (fun j i => X46 i j) 3 0 = -1 / 3 := by
  obtain ⟨r30, r31, r32, r33, r34, r35⟩ := X46_row3
  obtain ⟨r00, r01, r02, r03, r04, r05⟩ := X46_row0
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r00, r01, r02, r03, r04, r05, r30, r31, r32, r33, r34, r35]
  norm_num

private theorem X46_g31 : sampleCov (fun j i => X46 i j) 3 1 = -1 / 3 := by
  obtain ⟨r30, r31, r32, r33, r34, r35⟩ := X46_row3
  obtain ⟨r10, r11, r12, r13, r14, r15⟩ := X46_row1
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r10, r11, r12, r13, r14, r15, r30, r31, r32, r33, r34, r35]
  norm_num

private theorem X46_g32 : sampleCov (fun j i => X46 i j) 3 2 = -1 / 3 := by
  obtain ⟨r30, r31, r32, r33, r34, r35⟩ := X46_row3
  obtain ⟨r20, r21, r22, r23, r24, r25⟩ := X46_row2
  simp only [sampleCov_sum_gene, Fin.sum_univ_six,
    r20, r21, r22, r23, r24, r25, r30, r31, r32, r33, r34, r35]
  norm_num

private theorem X46_g33 : sampleCov (fun j i => X46 i j) 3 3 = 1 := by
  obtain ⟨r30, r31, r32, r33, r34, r35⟩ := X46_row3
  simp only [sampleCov_sum_gene, Fin.sum_univ_six, r30, r31, r32, r33, r34, r35]
  norm_num

private theorem X46_e00 : sampleCov (fun i j => X46 i j) 0 0 = 1 := by
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  simp only [sampleCov_sum_exp, Fin.sum_univ_four, c00, c10, c20, c30]
  norm_num

private theorem X46_e01 : sampleCov (fun i j => X46 i j) 0 1 = 0 := by
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c00, c10, c20, c30, c01, c11, c21, c31]
  norm_num

private theorem X46_e02 : sampleCov (fun i j => X46 i j) 0 2 = 0 := by
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c00, c10, c20, c30, c02, c12, c22, c32]
  norm_num

private theorem X46_e03 : sampleCov (fun i j => X46 i j) 0 3 = -1 := by
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c00, c10, c20, c30, c03, c13, c23, c33]
  norm_num

private theorem X46_e04 : sampleCov (fun i j => X46 i j) 0 4 = 0 := by
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c00, c10, c20, c30, c04, c14, c24, c34]
  norm_num

private theorem X46_e05 : sampleCov (fun i j => X46 i j) 0 5 = 0 := by
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c00, c10, c20, c30, c05, c15, c25, c35]
  norm_num

private theorem X46_e10 : sampleCov (fun i j => X46 i j) 1 0 = 0 := by
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c00, c10, c20, c30, c01, c11, c21, c31]
  norm_num

private theorem X46_e11 : sampleCov (fun i j => X46 i j) 1 1 = 1 := by
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  simp only [sampleCov_sum_exp, Fin.sum_univ_four, c01, c11, c21, c31]
  norm_num

private theorem X46_e12 : sampleCov (fun i j => X46 i j) 1 2 = 0 := by
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c01, c11, c21, c31, c02, c12, c22, c32]
  norm_num

private theorem X46_e13 : sampleCov (fun i j => X46 i j) 1 3 = 0 := by
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c01, c11, c21, c31, c03, c13, c23, c33]
  norm_num

private theorem X46_e14 : sampleCov (fun i j => X46 i j) 1 4 = -1 := by
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c01, c11, c21, c31, c04, c14, c24, c34]
  norm_num

private theorem X46_e15 : sampleCov (fun i j => X46 i j) 1 5 = 0 := by
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c01, c11, c21, c31, c05, c15, c25, c35]
  norm_num

private theorem X46_e20 : sampleCov (fun i j => X46 i j) 2 0 = 0 := by
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c00, c10, c20, c30, c02, c12, c22, c32]
  norm_num

private theorem X46_e21 : sampleCov (fun i j => X46 i j) 2 1 = 0 := by
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c01, c11, c21, c31, c02, c12, c22, c32]
  norm_num

private theorem X46_e22 : sampleCov (fun i j => X46 i j) 2 2 = 1 := by
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  simp only [sampleCov_sum_exp, Fin.sum_univ_four, c02, c12, c22, c32]
  norm_num

private theorem X46_e23 : sampleCov (fun i j => X46 i j) 2 3 = 0 := by
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c02, c12, c22, c32, c03, c13, c23, c33]
  norm_num

private theorem X46_e24 : sampleCov (fun i j => X46 i j) 2 4 = 0 := by
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c02, c12, c22, c32, c04, c14, c24, c34]
  norm_num

private theorem X46_e25 : sampleCov (fun i j => X46 i j) 2 5 = -1 := by
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c02, c12, c22, c32, c05, c15, c25, c35]
  norm_num

private theorem X46_e30 : sampleCov (fun i j => X46 i j) 3 0 = -1 := by
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c00, c10, c20, c30, c03, c13, c23, c33]
  norm_num

private theorem X46_e31 : sampleCov (fun i j => X46 i j) 3 1 = 0 := by
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c01, c11, c21, c31, c03, c13, c23, c33]
  norm_num

private theorem X46_e32 : sampleCov (fun i j => X46 i j) 3 2 = 0 := by
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c02, c12, c22, c32, c03, c13, c23, c33]
  norm_num

private theorem X46_e33 : sampleCov (fun i j => X46 i j) 3 3 = 1 := by
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  simp only [sampleCov_sum_exp, Fin.sum_univ_four, c03, c13, c23, c33]
  norm_num

private theorem X46_e34 : sampleCov (fun i j => X46 i j) 3 4 = 0 := by
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c03, c13, c23, c33, c04, c14, c24, c34]
  norm_num

private theorem X46_e35 : sampleCov (fun i j => X46 i j) 3 5 = 0 := by
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c03, c13, c23, c33, c05, c15, c25, c35]
  norm_num

private theorem X46_e40 : sampleCov (fun i j => X46 i j) 4 0 = 0 := by
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c00, c10, c20, c30, c04, c14, c24, c34]
  norm_num

private theorem X46_e41 : sampleCov (fun i j => X46 i j) 4 1 = -1 := by
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c01, c11, c21, c31, c04, c14, c24, c34]
  norm_num

private theorem X46_e42 : sampleCov (fun i j => X46 i j) 4 2 = 0 := by
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c02, c12, c22, c32, c04, c14, c24, c34]
  norm_num

private theorem X46_e43 : sampleCov (fun i j => X46 i j) 4 3 = 0 := by
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c03, c13, c23, c33, c04, c14, c24, c34]
  norm_num

private theorem X46_e44 : sampleCov (fun i j => X46 i j) 4 4 = 1 := by
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  simp only [sampleCov_sum_exp, Fin.sum_univ_four, c04, c14, c24, c34]
  norm_num

private theorem X46_e45 : sampleCov (fun i j => X46 i j) 4 5 = 0 := by
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c04, c14, c24, c34, c05, c15, c25, c35]
  norm_num

private theorem X46_e50 : sampleCov (fun i j => X46 i j) 5 0 = 0 := by
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  obtain ⟨c00, c10, c20, c30⟩ := X46_col0
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c00, c10, c20, c30, c05, c15, c25, c35]
  norm_num

private theorem X46_e51 : sampleCov (fun i j => X46 i j) 5 1 = 0 := by
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  obtain ⟨c01, c11, c21, c31⟩ := X46_col1
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c01, c11, c21, c31, c05, c15, c25, c35]
  norm_num

private theorem X46_e52 : sampleCov (fun i j => X46 i j) 5 2 = -1 := by
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  obtain ⟨c02, c12, c22, c32⟩ := X46_col2
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c02, c12, c22, c32, c05, c15, c25, c35]
  norm_num

private theorem X46_e53 : sampleCov (fun i j => X46 i j) 5 3 = 0 := by
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  obtain ⟨c03, c13, c23, c33⟩ := X46_col3
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c03, c13, c23, c33, c05, c15, c25, c35]
  norm_num

private theorem X46_e54 : sampleCov (fun i j => X46 i j) 5 4 = 0 := by
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  obtain ⟨c04, c14, c24, c34⟩ := X46_col4
  simp only [sampleCov_sum_exp, Fin.sum_univ_four,
    c04, c14, c24, c34, c05, c15, c25, c35]
  norm_num

private theorem X46_e55 : sampleCov (fun i j => X46 i j) 5 5 = 1 := by
  obtain ⟨c05, c15, c25, c35⟩ := X46_col5
  simp only [sampleCov_sum_exp, Fin.sum_univ_four, c05, c15, c25, c35]
  norm_num

/-- The sum of squared gene-gene entries over all `16` index pairs. -/
private theorem X46_fullGene :
    (∑ a, ∑ b, (sampleCov (fun j i => X46 i j) a b) ^ 2) = 16 / 3 := by
  simp only [Fin.sum_univ_four, X46_g00, X46_g01, X46_g02, X46_g03, X46_g10,
    X46_g11, X46_g12, X46_g13, X46_g20, X46_g21, X46_g22, X46_g23, X46_g30,
    X46_g31, X46_g32, X46_g33]
  norm_num

/-- The sum of squared diagonal gene-gene entries. -/
private theorem X46_diagGene :
    (∑ a : Fin 4, (sampleCov (fun j i => X46 i j) a a) ^ 2) = 4 := by
  simp only [Fin.sum_univ_four, X46_g00, X46_g11, X46_g22, X46_g33]
  norm_num

/-- The sum of squared off-diagonal gene-gene entries. -/
private theorem X46_offGene : (∑ x ∈ (Finset.univ : Finset (Fin 4)).offDiag,
    (sampleCov (fun j i => X46 i j) x.1 x.2) ^ 2) = 4 / 3 := by
  have hdecomp : (∑ a, ∑ b, (sampleCov (fun j i => X46 i j) a b) ^ 2)
      = (∑ x ∈ (Finset.univ : Finset (Fin 4)).diag,
        (sampleCov (fun j i => X46 i j) x.1 x.2) ^ 2)
        + (∑ x ∈ (Finset.univ : Finset (Fin 4)).offDiag,
          (sampleCov (fun j i => X46 i j) x.1 x.2) ^ 2) := by
    have h : (∑ x ∈ (Finset.univ : Finset (Fin 4)).diag
          ∪ (Finset.univ : Finset (Fin 4)).offDiag,
          (sampleCov (fun j i => X46 i j) x.1 x.2) ^ 2)
        = (∑ x ∈ (Finset.univ : Finset (Fin 4)).diag,
          (sampleCov (fun j i => X46 i j) x.1 x.2) ^ 2)
          + (∑ x ∈ (Finset.univ : Finset (Fin 4)).offDiag,
            (sampleCov (fun j i => X46 i j) x.1 x.2) ^ 2) :=
      Finset.sum_union (Finset.disjoint_diag_offDiag _)
    rw [Finset.diag_union_offDiag] at h
    rw [Finset.sum_product] at h
    exact h
  have hdiag : (∑ x ∈ (Finset.univ : Finset (Fin 4)).diag,
      (sampleCov (fun j i => X46 i j) x.1 x.2) ^ 2)
      = ∑ a, (sampleCov (fun j i => X46 i j) a a) ^ 2 := by
    simp only [Finset.diag, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rfl
  rw [X46_fullGene, hdiag, X46_diagGene] at hdecomp
  linarith

/-- On the `4 × 6` instance, `α̂² = 1 / 9`. -/
theorem X46_alphahatSq : alphahatSq X46 = 1 / 9 := by
  unfold alphahatSq
  rw [X46_offGene]
  norm_num

/-- The sum of squared experiment-experiment entries over all `36` index pairs. -/
private theorem X46_fullExp :
    (∑ a, ∑ b, (sampleCov (fun i j => X46 i j) a b) ^ 2) = 12 := by
  simp only [Fin.sum_univ_six, X46_e00, X46_e01, X46_e02, X46_e03, X46_e04,
    X46_e05, X46_e10, X46_e11, X46_e12, X46_e13, X46_e14, X46_e15, X46_e20,
    X46_e21, X46_e22, X46_e23, X46_e24, X46_e25, X46_e30, X46_e31, X46_e32,
    X46_e33, X46_e34, X46_e35, X46_e40, X46_e41, X46_e42, X46_e43, X46_e44,
    X46_e45, X46_e50, X46_e51, X46_e52, X46_e53, X46_e54, X46_e55]
  norm_num

/-- The sum of squared diagonal experiment-experiment entries. -/
private theorem X46_diagExp :
    (∑ a : Fin 6, (sampleCov (fun i j => X46 i j) a a) ^ 2) = 6 := by
  simp only [Fin.sum_univ_six, X46_e00, X46_e11, X46_e22, X46_e33, X46_e44,
    X46_e55]
  norm_num

/-- The sum of squared off-diagonal experiment-experiment entries. -/
private theorem X46_offExp : (∑ x ∈ (Finset.univ : Finset (Fin 6)).offDiag,
    (sampleCov (fun i j => X46 i j) x.1 x.2) ^ 2) = 6 := by
  have hdecomp : (∑ a, ∑ b, (sampleCov (fun i j => X46 i j) a b) ^ 2)
      = (∑ x ∈ (Finset.univ : Finset (Fin 6)).diag,
        (sampleCov (fun i j => X46 i j) x.1 x.2) ^ 2)
        + (∑ x ∈ (Finset.univ : Finset (Fin 6)).offDiag,
          (sampleCov (fun i j => X46 i j) x.1 x.2) ^ 2) := by
    have h : (∑ x ∈ (Finset.univ : Finset (Fin 6)).diag
          ∪ (Finset.univ : Finset (Fin 6)).offDiag,
          (sampleCov (fun i j => X46 i j) x.1 x.2) ^ 2)
        = (∑ x ∈ (Finset.univ : Finset (Fin 6)).diag,
          (sampleCov (fun i j => X46 i j) x.1 x.2) ^ 2)
          + (∑ x ∈ (Finset.univ : Finset (Fin 6)).offDiag,
            (sampleCov (fun i j => X46 i j) x.1 x.2) ^ 2) :=
      Finset.sum_union (Finset.disjoint_diag_offDiag _)
    rw [Finset.diag_union_offDiag] at h
    rw [Finset.sum_product] at h
    exact h
  have hdiag : (∑ x ∈ (Finset.univ : Finset (Fin 6)).diag,
      (sampleCov (fun i j => X46 i j) x.1 x.2) ^ 2)
      = ∑ a, (sampleCov (fun i j => X46 i j) a a) ^ 2 := by
    simp only [Finset.diag, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rfl
  rw [X46_fullExp, hdiag, X46_diagExp] at hdecomp
  linarith

/-- On the `4 × 6` instance, `ĉ² = 1 / 5`. -/
theorem X46_chatSq : chatSq X46 = 1 / 5 := by
  unfold chatSq
  rw [X46_offExp]
  norm_num

/-- On the `4 × 6` instance, the effective number of genes is `3`. -/
theorem X46_pEff : pEff X46 = 3 := by
  unfold pEff
  rw [X46_alphahatSq]
  norm_num

/-- On the `4 × 6` instance, the effective number of experiments is `3`. -/
theorem X46_nEff : nEff X46 = 3 := by
  unfold nEff
  rw [X46_chatSq]
  norm_num

/-- On the `4 × 6` instance, Eq. (6) holds. -/
theorem X46_eq6 : alphahatSq X46
    = ((4 : ℝ) * (1 + chatSq X46 * ((6 : ℝ) - 1)) - (6 : ℝ)) /
      ((6 : ℝ) * ((4 : ℝ) - 1)) := by
  simpa using
    (effectiveNumbers_coincide 4 6 (by decide) (by decide)
      X46 X46_doublyStandardized).1

/-- On the `4 × 6` instance, the effective numbers coincide. -/
theorem X46_effectiveNumbers : pEff X46 = nEff X46 :=
  (effectiveNumbers_coincide 4 6 (by decide) (by decide)
    X46 X46_doublyStandardized).2

/-- On the `4 × 6` instance, the gene-gene entry `(0, 1)` is `-1 / 3` and the
experiment-experiment entry `(0, 1)` is `0`. -/
theorem X46_correlations_nontrivial :
    sampleCov (fun j i => X46 i j) 0 1 = -1 / 3
      ∧ sampleCov (fun i j => X46 i j) 0 1 = 0 :=
  ⟨X46_g01, X46_e01⟩

end DomainsTest.Biology.StatisticalGenetics.EffectiveNumbersCoincide
