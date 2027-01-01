/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.Stabilization

/-! # The image of the finite block-diagonal homomorphism -/

@[expose] public section

namespace Matrix.GeneralLinearGroup

universe u v w

variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
  {R : Type w} [Semiring R]

/-- The two-block diagonal homomorphism of general linear groups is injective: its two inputs
are recovered from the diagonal blocks. This holds over a semiring, also for empty index types. -/
theorem blockDiagonalHom_injective : Function.Injective (blockDiagonalHom α β R) := by
  intro x y heq
  have h := congrArg Units.val heq
  rw [coe_blockDiagonalHom, coe_blockDiagonalHom] at h
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · exact congrArg Matrix.toBlocks₁₁ h
  · exact congrArg Matrix.toBlocks₂₂ h

/-- An invertible matrix on a sum of finite index types is in the image of the two-block
homomorphism exactly when both off-diagonal blocks are zero. No commutativity or nonemptiness
is needed: the diagonal blocks of the full inverse supply the two inverse matrices. -/
theorem mem_range_blockDiagonalHom_iff (g : GL (α ⊕ β) R) :
    g ∈ (blockDiagonalHom α β R).range ↔
      g.val.toBlocks₁₂ = 0 ∧ g.val.toBlocks₂₁ = 0 := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    change ((blockDiagonalHom α β R (a, b)).val.toBlocks₁₂ = 0) ∧
      ((blockDiagonalHom α β R (a, b)).val.toBlocks₂₁ = 0)
    simp [coe_blockDiagonalHom]
  · rintro ⟨upper, lower⟩
    have hg : Matrix.fromBlocks g.val.toBlocks₁₁ 0 0 g.val.toBlocks₂₂ = g.val := by
      rw [← upper, ← lower, Matrix.fromBlocks_toBlocks]
    have hRight : Matrix.fromBlocks g.val.toBlocks₁₁ 0 0 g.val.toBlocks₂₂ *
        Matrix.fromBlocks g.inv.toBlocks₁₁ g.inv.toBlocks₁₂ g.inv.toBlocks₂₁ g.inv.toBlocks₂₂ =
          Matrix.fromBlocks (1 : Matrix α α R) 0 0 (1 : Matrix β β R) := by
      rw [hg, Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_one]
      exact g.val_inv
    have hLeft :
        Matrix.fromBlocks g.inv.toBlocks₁₁ g.inv.toBlocks₁₂ g.inv.toBlocks₂₁ g.inv.toBlocks₂₂ *
          Matrix.fromBlocks g.val.toBlocks₁₁ 0 0 g.val.toBlocks₂₂ =
            Matrix.fromBlocks (1 : Matrix α α R) 0 0 (1 : Matrix β β R) := by
      rw [hg, Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_one]
      exact g.inv_val
    have h₁₁ := congrArg Matrix.toBlocks₁₁ hRight
    have h₂₂ := congrArg Matrix.toBlocks₂₂ hRight
    have h₁₁' := congrArg Matrix.toBlocks₁₁ hLeft
    have h₂₂' := congrArg Matrix.toBlocks₂₂ hLeft
    simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      at h₁₁ h₂₂ h₁₁' h₂₂'
    let a : GL α R := ⟨g.val.toBlocks₁₁, g.inv.toBlocks₁₁, h₁₁, h₁₁'⟩
    let b : GL β R := ⟨g.val.toBlocks₂₂, g.inv.toBlocks₂₂, h₂₂, h₂₂'⟩
    refine ⟨(a, b), Units.ext ?_⟩
    rw [coe_blockDiagonalHom]
    exact hg

end Matrix.GeneralLinearGroup
