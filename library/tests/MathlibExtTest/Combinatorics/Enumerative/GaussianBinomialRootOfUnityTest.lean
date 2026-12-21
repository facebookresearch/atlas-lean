/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Combinatorics.Enumerative.GaussianBinomialRootOfUnity

/-! # Concrete checks for q-commuting powers and Gaussian coefficients -/

open MathlibExt

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem isPrimitiveRoot_two_mod_seven : IsPrimitiveRoot (2 : ZMod 7) 3 := by
  rw [IsPrimitiveRoot.iff_orderOf, orderOf_eq_iff (by decide : 0 < 3)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  have : m = 1 ∨ m = 2 := by omega
  rcases this with rfl | rfl <;> decide

private theorem gaussBinom_at_cube_root :
    gaussBinom (2 : ZMod 7) 3 1 = 0 ∧ gaussBinom (2 : ZMod 7) 3 2 = 0 :=
  ⟨gaussBinom_eq_zero_of_isPrimitiveRoot (n := 3) (r := 1) (by decide)
      isPrimitiveRoot_two_mod_seven (by decide) (by decide),
    gaussBinom_eq_zero_of_isPrimitiveRoot (n := 3) (r := 2) (by decide)
      isPrimitiveRoot_two_mod_seven (by decide) (by decide)⟩

private theorem gaussBinom_at_cube_root_endpoints :
    gaussBinom (2 : ZMod 7) 3 0 = 1 ∧ gaussBinom (2 : ZMod 7) 3 3 = 1 := by
  simp

-- The order-one cube root leaves an interior coefficient nonzero.
private theorem gaussBinom_at_nonprimitive_cube_root :
    (1 : ZMod 7) ^ 3 = 1 ∧ ¬ IsPrimitiveRoot (1 : ZMod 7) 3 ∧
      gaussBinom (1 : ZMod 7) 3 1 = 3 ∧ gaussBinom (1 : ZMod 7) 3 1 ≠ 0 := by
  exact ⟨by decide, by simp [IsPrimitiveRoot.one_left_iff], by decide, by decide⟩

private def A : Matrix (Fin 2) (Fin 2) (ZMod 7) := !![1, 0; 0, -1]
private def B : Matrix (Fin 2) (Fin 2) (ZMod 7) := !![0, 1; 1, 0]

private theorem anticommute : A * B = (-1 : ZMod 7) • (B * A) := by decide

private theorem not_commute : A * B ≠ B * A := by decide

private theorem add_sq_of_anticommute : (A + B) ^ 2 = A ^ 2 + B ^ 2 := by
  have h : IsPrimitiveRoot (-1 : ZMod 7) 2 := IsPrimitiveRoot.neg_one 7 (by decide)
  exact add_pow_eq_pow_add_pow_of_isPrimitiveRoot_of_mul_eq_smul_mul (n := 2) (by decide) h anticommute

-- The two mixed terms at exponent three survive, so the full expansion is exercised.
private theorem add_cube_of_anticommute :
    (A + B) ^ 3 = A ^ 3 + B * A ^ 2 + B ^ 2 * A + B ^ 3 := by
  calc
    (A + B) ^ 3 = ∑ r ∈ Finset.range 4,
        gaussBinom (-1 : ZMod 7) 3 r • (B ^ r * A ^ (3 - r)) :=
      add_pow_eq_sum_gaussBinom_smul_of_mul_eq_smul_mul (q := (-1 : ZMod 7)) anticommute 3
    _ = _ := by
      have h₁ : gaussBinom (-1 : ZMod 7) 3 1 = 1 := by decide
      have h₂ : gaussBinom (-1 : ZMod 7) 3 2 = 1 := by decide
      simp [Finset.sum_range_succ, h₁, h₂]
