/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.WilliamsonNormalForm
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

open Matrix
open scoped Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.WilliamsonNormalForm

-- The product of the symplectic diagonal entries squares to the original determinant. This
-- simultaneously tests symplectic membership, positivity, the ordering, and the repeated block.
example {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hA : A.PosDef) :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i) ∧ Monotone d ∧ A.det = (∏ i, d i) ^ 2 := by
  obtain ⟨S, d, hpos, hm, h⟩ := A.exists_williamson_symplectic_normal_form hA
  refine ⟨d, hpos, hm, ?_⟩
  have hdet := congrArg Matrix.det h
  simpa only [det_mul, det_transpose, SymplecticGroup.det_eq_one S.2, one_mul, mul_one,
    det_fromBlocks_zero₂₁, det_diagonal, pow_two] using hdet

-- In dimension two the two diagonal entries must both be the geometric mean, even when the
-- ordinary eigenvalues are distinct. The matrix returned here is still required to be symplectic.
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let A := diagonal (Sum.elim (fun _ : Fin 1 => a) (fun _ : Fin 1 => b))
    ∃ S : symplecticGroup (Fin 1) ℝ, S.valᵀ * A * S.val = Real.sqrt (a * b) • 1 := by
  intro A
  have hA : A.PosDef := by
    apply PosDef.diagonal
    intro i; cases i with
    | inl i => exact ha
    | inr i => exact hb
  obtain ⟨S, d, hd, _, h⟩ := A.exists_williamson_symplectic_normal_form hA
  have hdet := congrArg Matrix.det h
  have hab : a * b = d 0 ^ 2 := by
    simpa [A, det_mul, SymplecticGroup.det_eq_one S.2, det_diagonal, Fintype.prod_sum_type,
      det_fromBlocks_zero₂₁, pow_two] using hdet
  have hroot : Real.sqrt (a * b) = d 0 := by rw [hab, Real.sqrt_sq (hd 0).le]
  refine ⟨S, h.trans ?_⟩
  rw [hroot]; ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [fromBlocks]

end MathlibExtTest.LinearAlgebra.Matrix.WilliamsonNormalForm
