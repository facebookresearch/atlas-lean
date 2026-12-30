/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementaryOrder

/-!
# Orders of elementary transvections

These examples test exact orders over residue rings, the integers, and a noncommutative
matrix ring. The final example computes an off-diagonal entry of a negative power.
-/

open Matrix Matrix.GeneralLinearGroup

private theorem h01 : (0 : Fin 2) ≠ 1 := by decide

/-- The coefficient `2` in `ZMod 8` has additive order four, not eight. -/
example : orderOf (elementary 0 1 h01 (2 : ZMod 8)) = 4 := by
  rw [orderOf_elementary]
  calc
    addOrderOf (2 : ZMod 8) = 8 / Nat.gcd 8 2 := by
      simpa only [Nat.cast_ofNat] using (ZMod.addOrderOf_coe' (a := 2) 8 (by decide))
    _ = 4 := by decide

/-- A zero coefficient gives the identity, of order one. -/
example : orderOf (elementary 0 1 h01 (0 : ZMod 8)) = 1 := by
  rw [orderOf_elementary, addOrderOf_zero]

/-- An integral transvection with coefficient one has infinite order. -/
example : orderOf (elementary 0 1 h01 (1 : ℤ)) = 0 := by
  rw [orderOf_elementary]
  have h := addOrderOf_nsmul_eq_zero (1 : ℤ)
  simpa only [Int.nsmul_eq_mul, mul_one, Int.natCast_eq_zero] using h

private abbrev MatrixCoeff := Matrix (Fin 2) (Fin 2) (ZMod 4)

/-- The coefficient is a nonzero off-diagonal matrix killed by doubling. -/
example : orderOf (elementary 0 1 h01 (Matrix.single 0 1 (2 : ZMod 4) : MatrixCoeff)) = 2 := by
  rw [orderOf_elementary]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine addOrderOf_eq_prime ?_ ?_
  · rw [two_nsmul, ← Matrix.single_add, show (2 : ZMod 4) + 2 = 0 by decide,
      Matrix.single_zero]
  · intro h
    have hentry := congrArg (fun A : MatrixCoeff => A 0 1) h
    have hz : (2 : ZMod 4) = 0 := by
      simpa only [Matrix.single_apply_same, Matrix.zero_apply] using hentry
    exact (by decide : (2 : ZMod 4) ≠ 0) hz

/-- The `(0,1)` entry of `E₀₁(1)⁻²` is `−2 = 6` in `ZMod 8`. -/
example :
    ((↑((elementary 0 1 h01 (1 : ZMod 8)) ^ (-2 : ℤ))) : Matrix (Fin 2) (Fin 2) (ZMod 8))
      0 1 = 6 := by
  have hz : (-2 : ℤ) • (1 : ZMod 8) = 6 := by decide
  rw [elementary_zpow_eq, hz]
  simp only [coe_elementary, Matrix.add_apply, Matrix.one_apply_ne h01,
    Matrix.single_apply_same, zero_add]
