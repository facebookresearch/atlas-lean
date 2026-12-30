/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.GroupModePurification
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for group-mode expression purification -/

open Matrix Domains.Biology.Omics.CellTypeMixture

local notation "F₀" => (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)

-- A single type has the same expression in both samples, so unequal observations cannot
-- be fitted exactly. A fit still exists even with only one gene for one type.
example : ∃ H, IsGroupModeFit !![1, 3] F₀ H ∧ H * F₀ ≠ !![1, 3] := by
  obtain ⟨H, h⟩ := exists_groupModeFit (M := !![1, 3]) (F := F₀)
    (by intro i j; fin_cases i; fin_cases j <;> norm_num)
    (by intro t j; fin_cases t; fin_cases j <;> norm_num)
    (by intro j; fin_cases j <;> norm_num)
  refine ⟨H, h, fun he => ?_⟩
  have h₀ := congrArg (fun A => A 0 0) he
  have h₁ := congrArg (fun A => A 0 1) he
  norm_num [Matrix.mul_apply] at h₀ h₁
  exact (by norm_num : (1 : ℝ) ≠ 3) (h₀.symm.trans h₁)

-- Nonnegativity alone is not enough: the constant row 2 beats the row 1.
example : ¬ IsGroupModeFit !![1, 3] F₀ !![1] := by
  intro h
  have hle := (h.2.2.2 0).2 (show ![(2 : ℝ)] ∈ Set.Ici 0 from by
    intro t; fin_cases t; norm_num)
  norm_num [Cslib.MachineLearning.LeastSquares.rss_eq_sum, Fin.sum_univ_two, mulVec,
    dotProduct] at hle

-- Two marker genes give different fitted rows for the same fractions.
example : IsGroupModeFit !![2, 2; 5, 5] F₀ !![2; 5] := by
  have h : IsFractionalAbundance !![2; 5] !![2, 2; 5, 5] F₀ := by
    refine ⟨?_, ?_, by decide, ?_, ?_⟩
    · intro i t; fin_cases i <;> fin_cases t <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro j; ext i; fin_cases i <;> fin_cases j <;> norm_num [mulVec, dotProduct]
    · intro t j; fin_cases t; fin_cases j <;> norm_num
  exact h.isGroupModeFit (by intro j; fin_cases j <;> norm_num)

-- A type absent from the sample cannot carry a negative value even at zero residual.
example : ¬ IsGroupModeFit !![2] !![1; 0] !![2, -1] := by
  intro h
  have hn : (0 : ℝ) ≤ -1 := h.2.2.2 0 |>.1 1
  norm_num at hn

-- A perfect reconstruction does not excuse a column that fails normalization.
example : ¬ IsGroupModeFit !![2] !![2] !![1] := by
  intro h
  have hs := h.2.2.1 0
  norm_num at hs
