/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BarrettJohnsonConverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

open MathlibExt.Algebra.BarrettJohnsonConverseAIMLinearAlgebraProblem15Wanted

-- The split partition cannot dominate the single row, padded with an empty row.
-- The failure is detected by the very first prefix.
example : ¬ (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsTotallyNonneg →
    symmetrizedFischerProduct A ![1, 1] ≤ symmetrizedFischerProduct A ![2, 0]) := by
  intro h
  have hprefix := barrettJohnsonConverse_holds 2 2 ![2, 0] ![1, 1] (by decide) (by decide)
    (by unfold Antitone; decide) (by unfold Antitone; decide)
    (by simp [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two]) h 1
  simp [Finset.sum_filter] at hprefix
