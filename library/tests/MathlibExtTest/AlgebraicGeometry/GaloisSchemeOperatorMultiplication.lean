/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisSchemeOperatorMultiplication

/-! Tests for `MathlibExt.AlgebraicGeometry.GaloisSchemeOperatorMultiplication`. -/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

namespace GaloisSchemeOperatorMultiplicationTest

#check @AbelianScheme.baseChange_multiplication
#check @galoisSchemeOperator_comp_pullback_map
#check @galoisSchemeOperator_comm_multiplication

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (A : AbelianScheme (Spec (.of k)))

/-- Galois conjugation commutes with multiplication by `2` on `A_K`. -/
example (σ : K ≃ₐ[k] K) :
    galoisSchemeOperator A.model K σ ≫ ((A.baseChange (fieldMap k K)).multiplication 2).left =
      ((A.baseChange (fieldMap k K)).multiplication 2).left ≫ galoisSchemeOperator A.model K σ :=
  galoisSchemeOperator_comm_multiplication K A σ 2

/-- Galois conjugation commutes with the base change of any endomorphism of `A`. -/
example (σ : K ≃ₐ[k] K) (f : A.model ⟶ A.model) :
    galoisSchemeOperator A.model K σ ≫ ((Over.pullback (fieldMap k K)).map f).left =
      ((Over.pullback (fieldMap k K)).map f).left ≫ galoisSchemeOperator A.model K σ :=
  galoisSchemeOperator_comp_pullback_map K f σ

end GaloisSchemeOperatorMultiplicationTest
