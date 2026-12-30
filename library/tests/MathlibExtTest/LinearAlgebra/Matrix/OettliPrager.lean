/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.OettliPrager
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # An exact two-row interval feasibility region -/

open Matrix

namespace OettliPragerTest

private abbrev A₀ : Matrix (Fin 2) (Fin 3) ℝ := !![0, 0, 0; 1, 2, 0]
private abbrev Δ : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 3; 0, 0, 7]
private abbrev x : Fin 3 → ℝ := ![-2, 1, 0]
private abbrev δ : Fin 2 → ℝ := ![1, 0]

-- The first row uses a matrix budget of 3 and a right-side budget of 1. In the second,
-- even an uncertain third coefficient contributes nothing since the third coordinate is zero.
example (s t : ℝ) :
    (∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 2 → ℝ), (∀ i j, |A i j - A₀ i j| ≤ Δ i j) ∧
      (∀ i, |b i - (![s, t] : Fin 2 → ℝ) i| ≤ δ i) ∧ A *ᵥ x = b) ↔ |s| ≤ 4 ∧ t = 0 := by
  rw [exists_mulVec_eq_of_interval_iff A₀ Δ _ δ x
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [Δ])
    (by intro i; fin_cases i <;> norm_num [δ])]
  rw [Fin.forall_fin_two]; norm_num [A₀, Δ, x, δ, mulVec, dotProduct, Fin.sum_univ_three]

end OettliPragerTest
