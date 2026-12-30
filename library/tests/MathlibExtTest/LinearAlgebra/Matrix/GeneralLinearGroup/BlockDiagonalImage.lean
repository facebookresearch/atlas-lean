/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.BlockDiagonalImage
import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.BlockUnipotent
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the image of the finite block-diagonal homomorphism -/

open Matrix Matrix.GeneralLinearGroup Matrix.GeneralLinearGroup.BlockElementary

namespace BlockDiagonalImageTest

/- The two empty-index cases use the actual block map, not a relabeled map. -/
example (g : GL (Fin 0 ⊕ Fin 2) ℤ) :
    g ∈ (blockDiagonalHom (Fin 0) (Fin 2) ℤ).range := by
  apply (mem_range_blockDiagonalHom_iff g).2
  exact ⟨by ext i j; exact Fin.elim0 i, by ext i j; exact Fin.elim0 j⟩

example (g : GL (Fin 2 ⊕ Fin 0) ℤ) :
    g ∈ (blockDiagonalHom (Fin 2) (Fin 0) ℤ).range := by
  apply (mem_range_blockDiagonalHom_iff g).2
  exact ⟨by ext i j; exact Fin.elim0 j, by ext i j; exact Fin.elim0 i⟩

/-- An independently constructed permutation block over a semiring belongs to the range. -/
private def swapCorner : Matrix (Fin 2) (Fin 2) ℕ := fun i j => if i = j then 0 else 1

private theorem swapCorner_sq : swapCorner * swapCorner = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapCorner, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private def swapBlock : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℕ :=
  Matrix.fromBlocks swapCorner 0 0 1

private theorem swapBlock_sq : swapBlock * swapBlock = 1 := by
  simp only [swapBlock, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.one_mul, swapCorner_sq, Matrix.fromBlocks_one]

private def swapUnit : GL (Fin 2 ⊕ Fin 1) ℕ := ⟨swapBlock, swapBlock, swapBlock_sq, swapBlock_sq⟩

example : swapUnit ∈ (blockDiagonalHom (Fin 2) (Fin 1) ℕ).range := by
  apply (mem_range_blockDiagonalHom_iff swapUnit).2
  exact ⟨rfl, rfl⟩

private def oneBlock : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 1

/- Each side separately distinguishes the range from a larger triangular subgroup. -/
example : upperUnit oneBlock ∉ (blockDiagonalHom (Fin 1) (Fin 1) ℤ).range := by
  intro membership
  have h := (mem_range_blockDiagonalHom_iff _).mp membership
  have entry := congrFun (congrFun h.1 (0 : Fin 1)) (0 : Fin 1)
  exact (one_ne_zero : (1 : ℤ) ≠ 0) entry

example : lowerUnit oneBlock ∉ (blockDiagonalHom (Fin 1) (Fin 1) ℤ).range := by
  intro membership
  have h := (mem_range_blockDiagonalHom_iff _).mp membership
  have entry := congrFun (congrFun h.2 (0 : Fin 1)) (0 : Fin 1)
  exact (one_ne_zero : (1 : ℤ) ≠ 0) entry

/- Equality in finite GL reflects equality of both diagonal inputs. -/
example (a b c d : GL (Fin 2) ℤ)
    (h : blockDiagonalHom (Fin 2) (Fin 2) ℤ (a, b) =
      blockDiagonalHom (Fin 2) (Fin 2) ℤ (c, d)) : a = c ∧ b = d := by
  have original : (a, b) = (c, d) := blockDiagonalHom_injective h
  exact ⟨congrArg Prod.fst original, congrArg Prod.snd original⟩

end BlockDiagonalImageTest
