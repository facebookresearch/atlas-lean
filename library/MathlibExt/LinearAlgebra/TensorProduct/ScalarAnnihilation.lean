/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Vanishing of tensors from annihilating scalar combinations

Suppose one scalar annihilates the first module and another annihilates
the second module. If a linear combination of those scalars is one,
every tensor is zero. The proof moves the two scalars to the respective
factors and then uses tensor induction.
-/

@[expose] public section

set_option autoImplicit false

universe uR uM uN

namespace TensorProduct

open scoped TensorProduct

variable {R : Type uR} [CommSemiring R]
  {M : Type uM} [AddCommMonoid M] [Module R M]
  {N : Type uN} [AddCommMonoid N] [Module R N]

/-- A scalar combination equal to one forces tensors of the two annihilated modules to vanish.

\(aM=0,\ bN=0,\ ua+vb=1\ \Longrightarrow\ M\otimes_R N=0\).

Source: derived here. -/
theorem eq_zero_of_annihilating_combination (a b u v : R)
    (h : u * a + v * b = 1) (hM : ∀ m : M, a • m = 0) (hN : ∀ n : N, b • n = 0)
    (z : M ⊗[R] N) : z = 0 := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro m n
    have ha : a • (m ⊗ₜ[R] n) = 0 := by
      rw [TensorProduct.smul_tmul', hM m, TensorProduct.zero_tmul]
    have hb : b • (m ⊗ₜ[R] n) = 0 := by
      rw [← TensorProduct.tmul_smul, hN n, TensorProduct.tmul_zero]
    calc
      m ⊗ₜ[R] n = (1 : R) • (m ⊗ₜ[R] n) := (one_smul R _).symm
      _ = (u * a + v * b) • (m ⊗ₜ[R] n) := by rw [h]
      _ = u • (a • (m ⊗ₜ[R] n)) + v • (b • (m ⊗ₜ[R] n)) := by
        rw [add_smul, mul_smul, mul_smul]
      _ = 0 := by simp only [ha, hb, smul_zero, add_zero]
  · intro x y hx hy
    rw [hx, hy, add_zero]

end TensorProduct
