/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Omics.RankProductClosedForm
import Mathlib.Tactic.NormNum

/-! # Tests of the rank product closed form -/

open Domains.Biology.Omics.RankProduct Polynomial

-- With one possible rank all the bands collapse to a single point.
example (d : Fin 2) (k : ℕ) : rankProductRecursion 1 d.val k 1 = 1 := by
  simpa using (rankProduct_piecewise_closedForm 1 le_rfl d).2.2.2.2.1 k 1 (by simp)

private lemma prim_one : prim 1 = X := by
  rw [prim, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [coeff_one, hi]
  · simp [mem_support_iff]

-- The two choices of boundary term give different polynomials already at level two.
example (d : ℝ) : rankProductBandCoefficients 2 d 2 0 = (1 - d, C d + X) := by
  simp [rankProductBandCoefficients, prim_one, show prim 0 = 0 by simp [prim]]

-- The interior split for d = 0 uses the clamped recursion, not the corrected lower bound.
example : rankProductRecursion 2 0 2 3 = 5 / 2 + 3 * Real.log (4 / 3) := by
  have h := (rankProduct_piecewise_closedForm 2 (by decide) 0).2.2.2.2.2.2.2.2.2.1
    2 1 3 (by norm_num) (by norm_num)
  norm_num [rankProductBandCoefficients, prim_one, show prim 0 = 0 by simp [prim]] at h
  have hl : Real.log (4 / 3) = Real.log 2 - Real.log (3 / 2) := by
    rw [show (4 : ℝ) / 3 = 2 / (3 / 2) by norm_num, Real.log_div (by norm_num) (by norm_num)]
  rw [h, hl]
  ring
