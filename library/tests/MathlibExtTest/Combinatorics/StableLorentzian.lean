/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.StableLorentzian

/-!
# A cubic stable polynomial

The squarefree monomial in three distinct variables exercises the recursive case of `L`.
-/

open MvPolynomial Finsupp UpperHalfPlane
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
open MathlibExt.Combinatorics.LorentzianToolboxWanted

example : (⟨X 0 * X 1 * X 2,
    ((isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 1)).mul (isHomogeneous_X ℝ 2)⟩ :
    H 3 3) ∈ L 3 3 := by
  apply stable_mem_L
  · right
    intro z
    simpa using mul_ne_zero (mul_ne_zero (z 0).ne_zero (z 1).ne_zero) (z 2).ne_zero
  · intro m
    change 0 ≤ (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℝ).coeff m
    simp only [X, monomial_mul_monomial, one_mul, coeff_monomial]
    split_ifs <;> norm_num
