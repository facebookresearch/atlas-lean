/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.GeneralLinearInvolutionCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Matrix.GeneralLinearGroup

open MathlibExt

private abbrev Fiber (K : Type*) [Field K] (n r : ℕ) :=
  {A : GeneralLinearGroup (Fin n) K // A ^ 2 = 1 ∧ ((A : Matrix (Fin n) (Fin n) K) - 1).rank = r}

private theorem field_card (p : ℕ) [NeZero p] : Nat.card (ZMod p) = p := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

-- In odd characteristic both scalar endpoints occur. The noncentral rank-one class has size 12.
example : Nat.card (Fiber (ZMod 3) 2 0) = 1 ∧ Nat.card (Fiber (ZMod 3) 2 1) = 12 ∧
    Nat.card (Fiber (ZMod 3) 2 2) = 1 := by
  have h (r : ℕ) := natCard_sq_eq_one_rank_sub_one_of_two_ne_zero (ZMod 3) (by decide) 2 r
  simp only [field_card] at h
  exact ⟨(h 0).trans (by decide), (h 1).trans (by decide), (h 2).trans (by decide)⟩

-- At the boundary 2r=n the second Gaussian factor is 1, leaving the first Gaussian factor
-- and the GL_r factor.
example : Nat.card (Fiber (ZMod 2) 4 2) = 210 := by
  have h := natCard_sq_eq_one_rank_sub_one_of_two_eq_zero (ZMod 2) (by decide) 4 2
  rw [field_card] at h
  exact h.trans (by decide)

-- Ranks above floor(n/2) are impossible in characteristic two.
example (K : Type*) [Field K] [Finite K] (h : (2 : K) = 0) (n r : ℕ) (hr : n < 2 * r) :
    Nat.card (Fiber K n r) = 0 := by
  rw [natCard_sq_eq_one_rank_sub_one_of_two_eq_zero K h,
    gaussBinom_eq_zero_of_lt (Nat.card K) (n - r) r (by omega), mul_zero, zero_mul]

-- The empty identity is counted even in characteristic two.
example : Nat.card (Fiber (ZMod 2) 0 0) = 1 := by
  have h := natCard_sq_eq_one_rank_sub_one_of_two_eq_zero (ZMod 2) (by decide) 0 0
  rw [field_card] at h
  exact h.trans (by decide)

-- Independently inspect all 16 two-by-two binary matrices. Besides the identity three square to I.
example : (Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) =>
    A * A = 1 ∧ A ≠ 1).card = 3 := by decide

end Matrix.GeneralLinearGroup
