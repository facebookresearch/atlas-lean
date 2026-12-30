/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd

/-!
# Spectral error of an odd polar polynomial iterate

In the compact singular vector bases, the error has diagonal entries `1 - sₖ i`, even when
some iterated entries `sₖ i` are negative. Multiplication by the two orthonormal frames
preserves the operator norm of this diagonal. The cubic Newton–Schulz update is the case
`q(y) = (3 - y) / 2`; the error formula itself needs no convergence assumption.

## References

* [N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express: Optimal Matrix Sign Methods
  and Their Application to the Muon Algorithm*
  (§2, equations (5)–(6), and Appendix E)][amsel2025polarexpressv5].
* [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm: An Anthology*
  (Appendix A, equations (36)–(37))][bernstein2024oldoptimizer].
-/

namespace Matrix

open Set
open scoped Matrix.Norms.L2Operator

variable {m n r : ℕ}

-- Left multiplication by an orthonormal frame preserves the Gram matrix, hence the norm.
private lemma norm_frame_mul (U : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) : ‖U * A‖ = ‖A‖ := by
  apply (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp
  rw [← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self]
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

/-- On a positive-rank compact SVD, the spectral error after finitely many odd steps is the
largest of the scalar errors. The diagonal iterate itself is given by
`oddPolarPolynomialEval_iterate_factorization`, which also applies to signed diagonal data. -/
public theorem oddPolarPolynomialEval_iterate_error (q : Polynomial ℝ) (k : ℕ)
    (X : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : X = U * diagonal s * Vᵀ) (hs : ∀ i, 0 < s i) (hr : 0 < r) :
    let Y := (oddPolarPolynomialEval q)^[k] X
    let sₖ := fun i => (oddPolarScalarEval q)^[k] (s i)
    IsGreatest (range fun i => |1 - sₖ i|) ‖X.polarFactor - Y‖ := by
  intro Y sₖ
  let d := fun i => 1 - sₖ i
  have hdiff : X.polarFactor - Y = U * diagonal d * Vᵀ := by
    dsimp only [Y, d]
    rw [hX, polarFactor_compact_svd U V s hU hV hs,
      oddPolarPolynomialEval_iterate_factorization q U V s hU hV k,
      ← diagonal_sub (fun _ => (1 : ℝ)) sₖ, diagonal_one, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul]
  rw [hdiff, Matrix.mul_assoc, norm_frame_mul U _ hU,
    ← l2_opNorm_conjTranspose (diagonal d * Vᵀ), conjTranspose_eq_transpose_of_trivial,
    transpose_mul, transpose_transpose, diagonal_transpose, norm_frame_mul V _ hV,
    l2_opNorm_diagonal]
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  simpa only [Real.norm_eq_abs] using IsGreatest.pi_norm d

end Matrix
