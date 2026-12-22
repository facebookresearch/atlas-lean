/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletCharacter.JacobiSum

@[expose] public section

/-!
Tests for Jacobi sums of Dirichlet characters.
-/

open scoped ArithmeticFunction.Moebius

namespace DirichletCharacter

-- The Gauss–Jacobi relation with the standard additive character, as in the source.
example {N : ℕ} [NeZero N] {χ₁ χ₂ : DirichletCharacter ℂ N} (h : (χ₁ * χ₂).IsPrimitive) :
    gaussSum χ₁ ZMod.stdAddChar * gaussSum χ₂ ZMod.stdAddChar =
      jacobiSum χ₁ χ₂ * gaussSum (χ₁ * χ₂) ZMod.stdAddChar :=
  gaussSum_mul_gaussSum_eq_jacobiSum_mul_gaussSum h _

-- Modulo `1`, the only character is trivial and primitive, and both sides of each
-- evaluation equal `1`.
example : jacobiSum (1 : DirichletCharacter ℂ 1) 1 = 1 := by
  simpa using jacobiSum_one_one (N := 1) ℂ

example (χ : DirichletCharacter ℚ 1) (hχ : χ.IsPrimitive) : jacobiSum χ 1 = 1 := by
  simpa using hχ.jacobiSum_one_right

-- Modulo `6`, `J(1, 1) = 6 (1 - 2/2)(1 - 2/3) = 0`: every residue `a` has `a` or `1 - a` even.
example : jacobiSum (1 : DirichletCharacter ℚ 6) 1 = 0 := by
  rw [jacobiSum_one_one]
  have : Nat.primeFactors 6 = {2, 3} := by
    rw [show 6 = 2 * 3 by rfl, Nat.primeFactors_mul two_ne_zero three_ne_zero,
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  simp [this]

-- Modulo `9`, `J(1, 1) = 9 (1 - 2/3) = 3`.
example : jacobiSum (1 : DirichletCharacter ℚ 9) 1 = 3 := by
  rw [jacobiSum_one_one]
  have : Nat.primeFactors 9 = {3} := by
    rw [show 9 = 3 ^ 2 by rfl, Nat.primeFactors_prime_pow two_ne_zero Nat.prime_three]
  rw [this]
  norm_num

-- For a primitive character modulo a non-squarefree modulus, `J(χ, χ⁻¹) = 0`.
example {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hN : ¬ Squarefree N) : jacobiSum χ χ⁻¹ = 0 := by
  rw [hχ.jacobiSum_inv, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hN]
  simp

end DirichletCharacter
