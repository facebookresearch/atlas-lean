/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.Intertwining

open Matrix MathlibExt.NumberTheory.BoundedTernary

-- For an identical pair the projection of X + X is zero.
example :
    let X : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
    let Y : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
    ∃ T : Matrix (Fin 2) (Fin 2) ℤ, T.det ≠ 0 ∧
      (∀ p : ℕ, p.Prime → ∃ i j, ¬(p : ℤ) ∣ T i j) ∧
        X * T = T * X ∧ Y * T = T * Y := by
  intro X Y
  apply exists_primitive_intertwiner (n := 1) (k := 0) <;> decide

-- Nonzero anticommutator and distinct pairs related by an integral shear.
example :
    let X : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; 1, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
    let Z : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; 1, -2]
    ∃ T : Matrix (Fin 2) (Fin 2) ℤ, T.det ≠ 0 ∧
      (∀ p : ℕ, p.Prime → ∃ i j, ¬(p : ℤ) ∣ T i j) ∧
        Y * T = T * X ∧ Z * T = T * Y := by
  intro X Y Z
  apply exists_primitive_intertwiner (n := 2) (k := 3) <;> decide
