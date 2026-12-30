/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Conv

/-!
# Uniqueness of Drazin inverses

In a monoid (in particular a ring), a Drazin inverse of `A` of index at most `k` (an element `X` commuting with `A` with
`X A X = X` and `A ^ (k + 1) X = A ^ k`) is unique: any two such `X`, `Y` are equal.

## Main results

* `eq_of_isDrazinInverse`
-/

@[expose] public section

/-- If `X` and `Y` both satisfy `A ^ (k + 1) * _ = A ^ k`, `_ * A * _ = _` and commute with `A`,
then `X = Y`. -/
theorem eq_of_isDrazinInverse {R : Type*} [Monoid R] (A X Y : R) (k : ℕ)
    (hX1 : A ^ (k + 1) * X = A ^ k)
    (hX2 : X * A * X = X)
    (hX3 : A * X = X * A)
    (hY1 : A ^ (k + 1) * Y = A ^ k)
    (hY2 : Y * A * Y = Y)
    (hY3 : A * Y = Y * A) :
    X = Y := by
  have hcAY : Commute A Y := hY3
  have hA_mul_pow : ∀ n : ℕ, A * A ^ n = A ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc A * A ^ (n + 1) = A * (A ^ n * A) := by rw [pow_succ]
        _ = A * A ^ n * A := by rw [← mul_assoc]
        _ = A ^ (n + 1) * A := by rw [ih]
        _ = A ^ (n + 2) := by rw [← pow_succ]
  have hpow (Z : R) (hZ : Z * A * Z = Z) (hAZ : A * Z = Z * A) :
      ∀ n : ℕ, Z = Z ^ (n + 1) * A ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc Z = Z * A * Z := hZ.symm
        _ = Z * Z * A := by rw [mul_assoc, hAZ, ← mul_assoc]
        _ = Z * (Z ^ (n + 1) * A ^ n) * A := by rw [← ih]
        _ = Z ^ (n + 2) * A ^ (n + 1) := by
          rw [← mul_assoc Z, ← pow_succ', mul_assoc, ← pow_succ]
  have hX_pow := hpow X hX2 hX3
  have hY_pow := hpow Y hY2 hY3
  have hXAY : X = A * X * Y := by
    calc X = X ^ (k + 1) * A ^ k := hX_pow k
      _ = X ^ (k + 1) * (A ^ (k + 1) * Y) := by rw [← hY1]
      _ = X ^ (k + 1) * A ^ (k + 1) * Y := by rw [← mul_assoc]
      _ = X ^ (k + 1) * A ^ k * A * Y := by rw [pow_succ A, ← mul_assoc]
      _ = X * A * Y := by rw [← hX_pow k]
      _ = A * X * Y := by rw [hX3]
  have hX_iter : ∀ n : ℕ, X = A ^ n * X * Y ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc X = A * X * Y := hXAY
        _ = A * (A ^ n * X * Y ^ n) * Y := by conv_lhs => rw [ih]
        _ = A * A ^ n * X * Y ^ n * Y := by simp only [← mul_assoc]
        _ = A ^ (n + 1) * X * Y ^ n * Y := by rw [hA_mul_pow]
        _ = A ^ (n + 1) * X * (Y ^ n * Y) := by rw [mul_assoc (A ^ (n + 1) * X)]
        _ = A ^ (n + 1) * X * Y ^ (n + 1) := by rw [← pow_succ]
  have hX_final : X = A ^ k * Y ^ (k + 1) := by
    have h := hX_iter (k + 1)
    calc X = A ^ (k + 1) * X * Y ^ (k + 1) := h
      _ = A ^ k * Y ^ (k + 1) := by rw [hX1]
  have hY_final : Y = A ^ k * Y ^ (k + 1) := by
    calc Y = Y ^ (k + 1) * A ^ k := hY_pow k
      _ = A ^ k * Y ^ (k + 1) := (hcAY.symm.pow_pow (k + 1) k).eq
  exact hX_final.trans hY_final.symm
