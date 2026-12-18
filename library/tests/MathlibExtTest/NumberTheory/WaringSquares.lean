/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WaringSquares

example : ∃ x : Fin 4 → ℕ, 0 = ∑ i, x i ^ 2 := Nat.isLeast_waring_squares.1 0

example : ¬ ∀ n : ℕ, ∃ x : Fin 3 → ℕ, n = ∑ i, x i ^ 2 := fun h ↦
  (by decide : ¬4 ≤ 3) (Nat.isLeast_waring_squares.2 h)
