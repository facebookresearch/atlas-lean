/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HaagerupRowCompletion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Examples of the Haagerup row-completion criterion -/

open scoped ComplexConjugate
open Complex Matrix

private abbrev CanComplete (p q : Fin 4 → ℂ) :=
  ∃ x u : Fin 2 → ℂ, (∀ j, ‖Fin.append p x j‖ = 1 ∧ ‖Fin.append q u j‖ = 1) ∧
    ∑ j, Fin.append p x j = 0 ∧ ∑ j, Fin.append q u j = 0 ∧
      ∑ j, Fin.append q u j * conj (Fin.append p x j) = 0

-- Nonzero partial sums, with genuinely complex entries and a negative Haagerup product.
example : CanComplete ![1, 1, -1, I] ![1, I, 1, -I] := by
  apply (exists_orthogonal_row_tails_iff_haagerup _ _ (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp)).mpr
  norm_num [Fin.sum_univ_four, Complex.ext_iff, Complex.normSq_apply, Complex.norm_def,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have h4 : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [h4, mul_comm (Real.sqrt 2) 2, mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

-- Both partial row sums vanish, but the partial inner product is two, not zero.
example : CanComplete ![1, -1, I, -I] ![1, I, -1, -I] := by
  apply (exists_orthogonal_row_tails_iff_haagerup _ _ (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp)).mpr
  norm_num [Fin.sum_univ_four, Complex.ext_iff, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

-- Each prefix can be completed separately to a zero row sum, but not together:
-- the first four entries agree, and two trailing unit products cannot cancel four.
example : ¬ CanComplete ![1, -1, 1, -1] ![1, -1, 1, -1] := by
  intro h
  have e := ((exists_orthogonal_row_tails_iff_haagerup _ _ (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp)).mp h).1
  norm_num [Fin.sum_univ_four, Complex.ext_iff, Complex.normSq_apply] at e
