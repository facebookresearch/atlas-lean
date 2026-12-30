/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Classification.HardMarginSVM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for affine and homogeneous hard-margin SVMs -/

namespace Cslib.MachineLearning.LogisticSVM

-- A positive example at the origin needs an offset. Zero weight has least possible cost.
example : IsAffineHardMarginSolution !![0] ![1] (by decide) (by decide)
    (by simp) ![0] 1 := by
  rw [isAffineHardMarginSolution_iff]
  simp only [Fin.forall_fin_one, dotProduct, Fin.sum_univ_one]
  constructor
  · norm_num
  · intro v c _
    simpa using mul_self_nonneg (v 0)

example (w : Fin 1 → ℝ) : ¬IsHomogeneousHardMarginSolution !![0] ![1] (by decide)
    (by decide) (by simp) w := by
  simp [isHomogeneousHardMarginSolution_iff, dotProduct]

-- With input -1/2 and label -1 the minimum weight is 2. Normalizing it loses the margin.
example : IsHomogeneousHardMarginSolution !![-(1 / 2)] ![-1] (by decide) (by decide)
    (by simp) ![2] := by
  rw [isHomogeneousHardMarginSolution_iff]
  norm_num [Fin.forall_fin_one, dotProduct]
  intro v hv
  have h : (2 : ℝ) ≤ v 0 := by linarith
  exact le_trans (by norm_num) (mul_self_le_mul_self (by norm_num) h)

example : ¬IsHomogeneousHardMarginSolution !![-(1 / 2)] ![-1] (by decide) (by decide)
    (by simp) ![1] := by
  norm_num [isHomogeneousHardMarginSolution_iff, Fin.forall_fin_one, dotProduct]

-- Opposite labels at the same input prevent even affine feasibility.
example (w : Fin 1 → ℝ) (b : ℝ) : ¬IsAffineHardMarginSolution !![1; 1] ![1, -1]
    (by decide) (by decide) (by simp [Fin.forall_fin_two]) w b := by
  rw [isAffineHardMarginSolution_iff]
  rintro ⟨h, _⟩
  simp [Fin.forall_fin_two, dotProduct] at h
  linarith

end Cslib.MachineLearning.LogisticSVM
