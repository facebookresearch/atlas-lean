/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Basic.Real.Basic

/-!
# Quadratic form of a Kronecker product on a vectorized matrix

For real square matrices `Q₁` and `Q₂` and a real matrix `X`, the quadratic form of the Kronecker
product `Q₁ ⊗ₖ Q₂` at the vectorization `vec X` is the trace of `Xᵀ * Q₂ * X * Q₁ᵀ`.

## Main results

* `Matrix.vec_dotProduct_kronecker_mulVec_vec`: the identity.

## References

* [J. H. Manton, R. Mahony and Y. Hua, *The geometry of weighted low-rank approximations*
  (p. 503) (not read; unverified)][manton2003geometry]
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

/-- **Quadratic form of a Kronecker product on a vectorized matrix.** Let $Q_1$ be a real
$m \times m$ matrix and $Q_2$ a real $n \times n$ matrix, and let $Q = Q_1 \otimes Q_2$ be their
Kronecker product, the $mn \times mn$ matrix with rows and columns indexed by the pairs $(j, i)$
and entries $Q_{(j, i), (j', i')} = (Q_1)_{jj'} (Q_2)_{ii'}$. For a real $n \times m$ matrix $X$
let $\operatorname{vec} X$ be its vectorization, with entries $(\operatorname{vec} X)_{(j, i)} =
X_{ij}$, so that the columns of $X$ are stacked. Then

$$(\operatorname{vec} X)^{\mathsf T} Q \operatorname{vec} X =
\operatorname{tr}(X^{\mathsf T} Q_2 X Q_1^{\mathsf T}).$$

Here the rows and columns are indexed by any finite types in place of $\{1, \dots, m\}$ and
$\{1, \dots, n\}$. The identity combines `Matrix.kronecker_mulVec_vec`, which gives
$Q \operatorname{vec} X = \operatorname{vec}(Q_2 X Q_1^{\mathsf T})$, with
`Matrix.vec_dotProduct_vec`.

Source: [J. H. Manton, R. Mahony and Y. Hua, *The geometry of weighted low-rank approximations*
(the sentence before Theorem 3, p. 503) (not read; unverified)][manton2003geometry]. -/
theorem vec_dotProduct_kronecker_mulVec_vec {m n : Type*} [Fintype m] [Fintype n]
    (Q₁ : Matrix m m ℝ) (Q₂ : Matrix n n ℝ) (X : Matrix n m ℝ) :
    vec X ⬝ᵥ (Q₁ ⊗ₖ Q₂) *ᵥ vec X = (Xᵀ * Q₂ * X * Q₁ᵀ).trace := by
  rw [kronecker_mulVec_vec, vec_dotProduct_vec, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

end Matrix
