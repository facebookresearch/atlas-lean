/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SupportedNonnegative
import Mathlib.Algebra.Order.Ring.Int

/-! # A positive matrix entry off the allowed support is invisible to the test -/

@[expose] public section

private def secondEntry : Matrix Unit (Fin 2) ℤ →ₗ[ℤ] ℤ where
  toFun A := A () 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

example : ∀ A : Matrix Unit (Fin 2) ℤ, (∀ i j, 0 ≤ A i j) →
    (∀ (_ : Unit) (j : Fin 2), j ≠ 0 → A () j = 0) → secondEntry A ≤ 0 := by
  apply (Matrix.forall_nonpos_of_nonneg_supported_iff (fun (_ : Unit) j => j = 0) secondEntry).2
  rintro ⟨⟩ j rfl
  change (0 : ℤ) ≤ 0
  exact le_rfl

example : ¬ ∀ A : Matrix Unit (Fin 2) ℤ, (∀ i j, 0 ≤ A i j) → secondEntry A ≤ 0 := by
  intro h
  have h₁ := h (Matrix.single () 1 1) (by
    intro i j
    rw [Matrix.single_apply]
    split <;> simp)
  change (1 : ℤ) ≤ 0 at h₁
  exact (by decide : ¬ (1 : ℤ) ≤ 0) h₁
