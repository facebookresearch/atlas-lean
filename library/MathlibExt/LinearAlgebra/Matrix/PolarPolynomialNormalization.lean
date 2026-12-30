/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
import MathlibExt.LinearAlgebra.Matrix.NearestSemiOrthogonal

/-! # The Frobenius norm of a factorization in orthonormal column frames

The squared Frobenius norm of $U \operatorname{diag}(d) V^T$, where $U$ and $V$ have orthonormal
columns, is the sum of the squares of the entries of $d$. The convergence of the cubic iteration
from a matrix divided by its Frobenius norm, `polarNewtonSchulz_normalized`, is in
`MathlibExt.LinearAlgebra.Matrix.PolarNewtonSchulzNormalized`.

## References

- [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
  (§1, notation for the Frobenius norm and rank-reduced SVD)][amsel2025polarexpressv5].
-/

@[expose] public section

namespace Matrix

open scoped Matrix.Norms.Frobenius

variable {m n r : ℕ}

/-- A rectangular factorization in orthonormal column frames has squared
Frobenius norm equal to the sum of the squared diagonal entries. The
entries can be signed, and the empty diagonal has squared norm zero.

Derived here from the Frobenius trace formula and cyclicity of trace.

Source: [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
(§1, notation for the Frobenius norm and rank-reduced SVD)][amsel2025polarexpressv5]. -/
theorem frobenius_sq_of_orthonormal_factors
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ‖U * diagonal d * Vᵀ‖ ^ (2 : ℕ) = ∑ i, d i ^ (2 : ℕ) := by
  rw [frobenius_sq_eq_trace, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose]
  have hgram : V * (diagonal d * Uᵀ) * (U * diagonal d * Vᵀ) =
      V * diagonal (fun i => d i ^ (2 : ℕ)) * Vᵀ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
    rw [← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal]
    simp only [pow_two]
  rw [hgram, trace_mul_comm (V * diagonal _), ← Matrix.mul_assoc, hV,
    Matrix.one_mul, trace_diagonal]

end Matrix
