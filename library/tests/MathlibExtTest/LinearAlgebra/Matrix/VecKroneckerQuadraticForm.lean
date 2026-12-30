/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.VecKroneckerQuadraticForm

/-! # Tests for the quadratic form of a Kronecker product on a vectorized matrix -/

open Matrix
open scoped Kronecker

namespace MathlibExtTest.LinearAlgebra.Matrix.VecKroneckerQuadraticForm

/-- With both factors the identity, the quadratic form is the squared Frobenius norm
`tr (Xᵀ X)`, here for a `2 × 3` matrix. -/
example (X : Matrix (Fin 2) (Fin 3) ℝ) :
    vec X ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ vec X =
      (Xᵀ * X).trace := by
  simpa using vec_dotProduct_kronecker_mulVec_vec 1 1 X

/-- With `1 × 1` matrices the identity reads `x (a ⊗ b) x = a b x²`. -/
example (a b x : ℝ) :
    vec !![x] ⬝ᵥ (!![a] ⊗ₖ !![b]) *ᵥ vec !![x] = a * b * x ^ 2 := by
  rw [vec_dotProduct_kronecker_mulVec_vec]
  simp [Matrix.trace, Matrix.mul_apply]
  ring

end MathlibExtTest.LinearAlgebra.Matrix.VecKroneckerQuadraticForm
