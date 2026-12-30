/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.SplitVariable
import Mathlib.Tactic.FinCases

/-! # Tests for separating one variable of a multiaffine polynomial -/

open MvPolynomial SplitVariable

/-- Removing the sole variable from $X_0$ leaves the two constants zero and one. -/
example : ∃ u v : MvPolynomial {j : Fin 1 // j ≠ 0} ℝ,
    rename Subtype.val u = (0 : MvPolynomial (Fin 1) ℝ) ∧ rename Subtype.val v = 1 := by
  have h := decompose (n := 1) le_rfl (X 0) (X_ne_zero _) (by simp [degreeOf_X]) 0
  simpa using h.1

/-- Splitting $1+X_0 X_1$ at $X_0$ keeps $X_1$ as the linear coefficient. -/
example : ∃ u v : MvPolynomial {j : Fin 2 // j ≠ 0} ℝ,
    rename Subtype.val u = (1 : MvPolynomial (Fin 2) ℝ) ∧ rename Subtype.val v = X 1 ∧
    1 + X 0 * X 1 = rename Subtype.val u + X 0 * rename Subtype.val v := by
  let f : MvPolynomial (Fin 2) ℝ := 1 + X 0 * X 1
  have hf : f ≠ 0 := by
    intro h
    have he := congrArg (eval (fun _ ↦ (0 : ℝ))) h
    simp [f] at he
  have hd (i : Fin 2) : f.degreeOf i ≤ 1 := by
    refine (degreeOf_add_le i _ _).trans (max_le (by simp) ((degreeOf_mul_le i _ _).trans ?_))
    fin_cases i <;> simp [degreeOf_X]
  obtain ⟨⟨u, v, hu, hv⟩, h⟩ := decompose (by decide) f hf hd 0
  refine ⟨u, v, ?_, ?_, ?_⟩
  · simpa [f] using hu
  · simpa [f, pderiv_mul, pderiv_one, Pi.single_apply] using hv
  · rw [hu, hv]
    exact h

/-- A constant has no linear part in the chosen variable. -/
example : ∃ u v : MvPolynomial {j : Fin 2 // j ≠ 1} ℝ,
    rename Subtype.val u = (1 : MvPolynomial (Fin 2) ℝ) ∧ rename Subtype.val v = 0 := by
  have h := decompose (n := 2) (by decide) 1 one_ne_zero (by simp) 1
  simpa [pderiv_one] using h.1
