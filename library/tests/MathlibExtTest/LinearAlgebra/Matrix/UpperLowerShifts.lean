/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.UpperLowerShifts

/-!
# Tests of the two shifts

Size one gives zero shifts. Taking as many steps as possible reads the first diagonal entry.
Over a nontrivial ring the product depends on the order of the shifts already in size two.
-/

open Matrix

variable {R : Type*} [Ring R]

example : (1 : Matrix (Fin 1) (Fin 1) R) = single 0 0 1 := by
  apply sub_eq_zero.mp
  simpa using (upperShift_mul_lowerShift R 0).symm

example {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    let X := ∑ i : Fin n, single i.succ i.castSucc (1 : R)
    let Z := ∑ i : Fin n, single i.castSucc i.succ (1 : R)
    let Y := single (Fin.last n) (Fin.last n) (1 : R)
    (Y * X ^ n * A * Z ^ n * Y) (Fin.last n) (Fin.last n) = A 0 0 := by
  intro X Z Y
  have he := last_single_mul_shift_pow A (Fin.last n)
  rw [Fin.rev_last, Fin.val_last] at he
  rw [he, single_apply_same]

example [Nontrivial R] :
    let X := single (1 : Fin 2) (0 : Fin 2) (1 : R)
    let Z := single (0 : Fin 2) (1 : Fin 2) (1 : R)
    Z * X ≠ X * Z := by
  intro X Z h
  have := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 0 0) h
  simp [X, Z] at this
