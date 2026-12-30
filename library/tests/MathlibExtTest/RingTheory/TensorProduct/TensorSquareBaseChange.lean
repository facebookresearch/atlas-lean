/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import MathlibExt.RingTheory.TensorProduct.TensorSquareBaseChange

/-!
# Tests for base change of the tensor square

The generic examples state the result for commutative rings in independent universes, with no
flatness hypothesis. The concrete examples reduce the product ring `ℤ × ℤ` modulo two, a base
change that is not flat over `ℤ`.
-/

open scoped TensorProduct

namespace MathlibExtTest.RingTheory.TensorProduct.TensorSquareBaseChange

open Algebra.TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Generic

universe u v w

variable (A : Type u) (B : Type v) (A' : Type w) [CommRing A] [CommRing B] [CommRing A']
  [Algebra A B] [Algebra A A']

example : ∃ Φ : (B ⊗[A] B) ⊗[A] A' ≃ₐ[A'] (B ⊗[A] A') ⊗[A'] (B ⊗[A] A'),
    (∀ (b c : B) (a' : A'),
      Φ ((b ⊗ₜ[A] c) ⊗ₜ[A] a') = (b ⊗ₜ[A] (1 : A')) ⊗ₜ[A'] (c ⊗ₜ[A] a')) ∧
    ∀ x, lmul' A' (S := B ⊗[A] A') (Φ x) = map (lmul' A (S := B)) (AlgHom.id A A') x := by
  obtain ⟨Φ, hΦ, hμ⟩ := exists_algEquiv_tensorSquare_baseChange A B A'
  exact ⟨Φ, hΦ, fun x ↦ DFunLike.congr_fun hμ x⟩

/-- The scalars of `A'` enter through the right factor of `(B ⊗[A] B) ⊗[A] A'`. -/
example (b c : B) (s t : A') :
    tensorSquareBaseChange A B A' ((b ⊗ₜ[A] c) ⊗ₜ[A] (s * t)) =
      s • ((b ⊗ₜ[A] (1 : A')) ⊗ₜ[A'] (c ⊗ₜ[A] t)) := by
  rw [← tensorSquareBaseChange_tmul, ← map_smul]
  simp [Algebra.smul_def, right_algebraMap_apply]

/-- Diagonal differences go to diagonal differences. -/
example (b : B) :
    tensorSquareBaseChange A B A' (((1 : B) ⊗ₜ[A] b - b ⊗ₜ[A] 1) ⊗ₜ[A] 1) =
      (1 : B ⊗[A] A') ⊗ₜ[A'] (b ⊗ₜ[A] (1 : A')) -
        (b ⊗ₜ[A] (1 : A')) ⊗ₜ[A'] (1 : B ⊗[A] A') := by
  rw [_root_.TensorProduct.sub_tmul, map_sub, tensorSquareBaseChange_tmul,
    tensorSquareBaseChange_tmul, one_def]

end Generic

/-- The inverse multiplies the two scalars: over `ZMod 2`, `1 + 1` makes this tensor vanish. -/
example (b c : ℤ × ℤ) :
    (tensorSquareBaseChange ℤ (ℤ × ℤ) (ZMod 2)).symm ((b ⊗ₜ 1) ⊗ₜ (c ⊗ₜ (1 + 1))) = 0 := by
  rw [tensorSquareBaseChange_symm_tmul, one_mul, show (1 + 1 : ZMod 2) = 0 from rfl,
    _root_.TensorProduct.tmul_zero]

/-- The two orthogonal idempotents of `ℤ × ℤ` multiply to zero after base change as well. -/
example : lmul' (ZMod 2) (S := (ℤ × ℤ) ⊗[ℤ] ZMod 2)
    (tensorSquareBaseChange ℤ (ℤ × ℤ) (ZMod 2) (((1, 0) ⊗ₜ (0, 1)) ⊗ₜ 1)) = 0 := by
  rw [tensorSquareBaseChange_tmul, lmul'_apply_tmul, tmul_mul_tmul, Prod.mk_mul_mk, one_mul,
    zero_mul, Prod.mk_zero_zero, _root_.TensorProduct.zero_tmul]

end MathlibExtTest.RingTheory.TensorProduct.TensorSquareBaseChange
