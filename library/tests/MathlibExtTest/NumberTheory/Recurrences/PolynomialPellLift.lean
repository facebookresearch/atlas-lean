/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.PolynomialPellLift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for polynomial Pell lifts -/

open Polynomial PellLift MetaMathlibExt

/-- The second indeterminate maps to the second basis vector. -/
example : coordinates (3 : ℚ) (AdjoinRoot.root (X ^ 2 - C 3)) = ⟨0, 1⟩ :=
  to_root 3

/-- The positive third power has second coordinate $4t^2-1$. -/
example : (base (X : ℚ[X]) ^ 3).im = 4 * X ^ 2 - 1 := by
  rw [im_eq_rFibonacci, rFibonacciPolynomial_succ_of_le (n := 2) _ _ (by decide),
    rFibonacciPolynomial_succ_of_le (n := 1) _ _ le_rfl, Nat.sub_self,
    rFibonacciPolynomial_zero, rFibonacciPolynomial_succ_of_lt (n := 0) _ _ (by decide)]
  norm_num
  ring

local notation "T" => ((X : ℚ[X]) ^ 2 + C 2)

/-- For $N=-2$ the signed second coordinate is $-2T$ and the quotient is $-2$.
Here $T-1=t^2+1$ has no rational root. -/
example :
    let y := -(base T ^ 2).im
    y = -2 * T ∧ (y - (-2)) / (T - 1) = -2 := by
  intro y
  have hy : y = -2 * T := by
    simp [y, sq, base]
    ring
  have he : y - (T - 1) * ((y - (-2)) / (T - 1)) = -2 := by
    simpa only [show Int.natAbs (-2) = 2 from rfl, show Int.sign (-2) = -1 from rfl,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_one_mul, y] using
      (PellLift.lift T (by rw [natDegree_X_pow_add_C]; decide) (-2) (by decide)).2.2.2.1
  have hn : T - 1 ≠ 0 := sub_ne_zero.mpr (X_pow_add_C_ne_one (by decide) 2)
  refine ⟨hy, mul_left_cancel₀ hn ?_⟩
  linear_combination hy - he
