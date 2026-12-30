/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.InverseGramSign
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tests for the signed coordinates of the inverse matrix action -/

open Matrix WithLp

/-- In dimension one, $m=10/9$ puts the eigenvalue exactly on the lower boundary. -/
example : 1 / (2 * (10 / 9 : ℝ)) ≤
    (-1 : ℝ) * ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ ![-1]) 0 := by
  have hA : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := isHermitian_one
  refine hA.sign_mul_inv_mulVec_ge (m := 10 / 9) (by norm_num) ?_ ?_ (toLp 2 ![-1]) ?_ 0
  · intro i
    have he := hA.eigenvalues_mem_spectrum_real i
    simp only [spectrum.one_eq, Set.mem_singleton_iff] at he
    norm_num [he]
  · have h : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (10 / 9 : ℝ) • 1 =
        (1 - 10 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rw [sub_smul, one_smul]
    rw [h, map_smul, map_one, norm_smul, norm_one, Real.norm_eq_abs]
    norm_num
  · intro j
    fin_cases j
    exact Or.inr rfl

/-- Both coordinates are covered for a mixed sign vector. -/
example (i : Fin 2) : 1 / (2 * (1 : ℝ)) ≤
    ![1, -1] i * ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ ![1, -1]) i := by
  have hA : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := isHermitian_one
  refine hA.sign_mul_inv_mulVec_ge zero_lt_one ?_ ?_ (toLp 2 ![1, -1]) ?_ i
  · intro j
    have he := hA.eigenvalues_mem_spectrum_real j
    simp only [spectrum.one_eq, Set.mem_singleton_iff] at he
    norm_num [he]
  · simp only [one_smul, sub_self, map_zero, norm_zero]
    positivity
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
