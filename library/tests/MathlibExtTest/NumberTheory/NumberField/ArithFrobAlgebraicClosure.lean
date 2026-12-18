/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.ArithFrobAlgebraicClosure

/-! Tests for `MathlibExt.NumberTheory.NumberField.ArithFrobAlgebraicClosure`. -/

namespace ArithFrobAlgebraicClosureTest

#check @AlgebraicClosure.exists_isArithFrobAt
#check @AlgebraicClosure.existsArithFrob
#check @AlgebraicClosure.exists_algEquiv_quotient_frobenius
#check @AlgebraicClosure.stabilizerHom_surjective_rat

/-- An arithmetic Frobenius element at a prime over `2`. -/
example : ∃ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal ∧
    𝔭.under ℤ = Ideal.span {((2 : ℕ) : ℤ)} ∧
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ 𝔭 :=
  AlgebraicClosure.existsArithFrob 2 Nat.prime_two

end ArithFrobAlgebraicClosureTest
