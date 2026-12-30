/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
import MathlibExt.Analysis.InnerProductSpace.OrthonormalTriangularization

/-!
# Schur decomposition

Every square complex matrix is unitarily similar to an upper-triangular matrix:
`Matrix.exists_unitaryGroup_isUpperTriangular`.
-/

@[expose] public section

open Matrix MathlibExt.Analysis.InnerProductSpace.OrthonormalTriangularization
open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]

/--
**Schur decomposition of a complex square matrix.** Let $A$ be a square complex matrix whose rows
and columns are indexed by a finite linearly ordered type $n$. Then there are a unitary matrix $U$,
with conjugate transpose $U^*$, and a matrix $T$ that is upper triangular with respect to the order
on $n$ (that is, $T_{ij} = 0$ whenever $j < i$) such that $A = U T U^*$.

Source: I. Schur, Uber charakteristische Wurzeln, Math. Ann. 66 (1909), 488-510, DOI
10.1007/BF01450045.
Proves `Wanted` entry `schur_decomposition`, restated over `Matrix.unitaryGroup` in place of the
entry's `IsUnitaryMatrix`.
-/
theorem exists_unitaryGroup_isUpperTriangular (A : Matrix n n ℂ) :
    ∃ (U : Matrix.unitaryGroup n ℂ) (T : Matrix n n ℂ),
      T.IsUpperTriangular ∧ A = (U : Matrix n n ℂ) * T * star (U : Matrix n n ℂ) := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_isUpperTriangular_of_complex
    (F := EuclideanSpace ℂ n) finrank_euclideanSpace (toEuclideanLin A)
  let c := EuclideanSpace.basisFun n ℂ
  have hU := c.toMatrix_orthonormalBasis_mem_unitary b
  have hA : LinearMap.toMatrix c.toBasis c.toBasis (toEuclideanLin A) = A :=
    LinearMap.toMatrix_toLin c.toBasis c.toBasis A
  refine ⟨⟨_, hU⟩, _, hb, ?_⟩
  change A = c.toBasis.toMatrix b * _ * star (c.toBasis.toMatrix b)
  rw [← b.coe_toBasis, basis_toMatrix_mul_linearMap_toMatrix,
    ← linearMap_toMatrix_mul_basis_toMatrix b.toBasis c.toBasis, hA, b.coe_toBasis,
    Matrix.mul_assoc, mem_unitaryGroup_iff.mp hU, Matrix.mul_one]

end Matrix
