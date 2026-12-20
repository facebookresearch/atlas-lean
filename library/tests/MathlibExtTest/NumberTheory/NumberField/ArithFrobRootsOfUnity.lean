/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.ArithFrobRootsOfUnity
public import MathlibExt.NumberTheory.NumberField.ArithFrobAlgebraicClosure

/-! Tests for `MathlibExt.NumberTheory.NumberField.ArithFrobRootsOfUnity`. -/

namespace ArithFrobRootsOfUnityTest

#check @AlgebraicClosure.apply_eq_pow_of_isArithFrobAt

/-- At a maximal ideal over `3` and an arithmetic Frobenius element there, which
`AlgebraicClosure.existsArithFrob` provides, `σ (-1) = (-1) ^ 3`. -/
example : ∃ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal ∧
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ 𝔭 ∧
      σ (-1) = (-1) ^ 3 := by
  obtain ⟨𝔭, h𝔭, hu, σ, hσ⟩ := AlgebraicClosure.existsArithFrob 3 Nat.prime_three
  exact ⟨𝔭, h𝔭, σ, hσ, AlgebraicClosure.apply_eq_pow_of_isArithFrobAt Nat.prime_three
    (m := 2) (by decide) 𝔭 hu σ hσ (by norm_num)⟩

/-- An arithmetic Frobenius element at a prime over `p` acts on all the `m`-th roots of unity,
`p ∤ m`, as `ζ ↦ ζ ^ p`. -/
example {p m : ℕ} (hp : p.Prime) (hpm : p.Coprime m)
    (𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (h𝔭 : 𝔭.under ℤ = Ideal.span {(p : ℤ)})
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : IsArithFrobAt ℤ σ 𝔭) :
    ∀ ζ : AlgebraicClosure ℚ, ζ ^ m = 1 → σ ζ = ζ ^ p :=
  fun _ hζ ↦ AlgebraicClosure.apply_eq_pow_of_isArithFrobAt hp hpm 𝔭 h𝔭 σ hσ hζ

end ArithFrobRootsOfUnityTest
