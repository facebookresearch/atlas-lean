/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.IrvineConjectureSSupExponentKimberlingWord

/-! # Tests for the critical exponent of Kimberling's word -/

namespace MetaMathlibExt

private def exponents : Set ℝ := {e : ℝ | ∃ i m p : ℕ, 0 < m ∧ 0 < p ∧
  (∀ j, j + p < m → kimberlingWord (i + j) = kimberlingWord (i + j + p)) ∧ e = m / p}

-- The first four consecutive ones give a factor with exponent four.
example : (4 : ℝ) ∈ exponents := by
  refine ⟨6, 4, 1, by decide, by decide, ?_, by norm_num⟩
  intro j hj
  have h : ∀ j : Fin 3, kimberlingWord (6 + j) = kimberlingWord (6 + j + 1) := by decide
  exact h ⟨j, by omega⟩

-- The supremum exceeds five, and the rational number 26/5 is a strict upper bound.
example : 5 < sSup exponents ∧ sSup exponents < 26 / 5 := by
  have h : sSup exponents = (2 * √3 + 12) / 3 := sSup_exponent_kimberlingWord
  rw [h]
  have hsq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  have hlo : (3 : ℝ) / 2 < √3 := by nlinarith
  have hhi : (√3 : ℝ) < 9 / 5 := by nlinarith
  constructor <;> linarith

end MetaMathlibExt
