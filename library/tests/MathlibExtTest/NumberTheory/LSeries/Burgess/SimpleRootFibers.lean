/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.Burgess.SimpleRootFibers
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

open Polynomial Finset

-- With six Frobenius blocks, multiplicity nine gives a nontrivial bound.
example (s : Finset (ZMod 101)) (hs : ∀ x ∈ s, x ^ 50 = 1) : #s ≤ 84 := by
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have h := card_pow_fiber_mul_le (E := 50) (r := 2) (B := 6) (M := 9)
    (X : (ZMod 101)[X]) natTrailingDegree_X (by rw [ZMod.card])
    (by rw [ZMod.card]; decide) (by rw [natDegree_X]; decide) 1 one_ne_zero s
    (by simpa using hs)
  rw [ZMod.card, natDegree_X] at h
  omega

-- The character estimate applies in arbitrary characteristic.
example {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (h : χ ≠ 1)
    (h₂ : orderOf χ = 2) : ‖∑ x : F, χ x‖ ≤ 201 * Real.sqrt (Fintype.card F) := by
  simpa using norm_sum_mulChar_eval_le (d := 1) χ h h₂ X natTrailingDegree_X natDegree_X.le
